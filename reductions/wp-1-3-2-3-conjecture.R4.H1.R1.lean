import OMAReductions.R_wp_1_3_2_3_conjecture_R4
import Mathlib
/- 线性扩张中名次差的对数凹性、偏移界、插入估计、计数转换。 -/
namespace OMA.R_wp_1_3_2_3_conjecture_R4_H1_R1
open scoped Classical
open Finset
def H1 : Prop := ∀ (r : ℕ → ℕ → Prop) (p : List ℕ) (W : List (List ℕ)),
  (∀ x, ¬r x x) → (∀ {x y z}, r x y → r y z → r x z) →
  p.Nodup → W.Nodup →
  (∀ w, w ∈ W ↔ w.Perm p ∧ ∀ x ∈ w, ∀ y ∈ w, r x y → w.idxOf x < w.idxOf y) →
  ∀ x ∈ p, ∀ y ∈ p, x ≠ y → ∀ k : ℕ, 1 < k →
  let c := fun i => W.countP fun w => decide (w.idxOf y = w.idxOf x + i)
  c (k-1) * c (k+1) ≤ c k ^ 2

def H2 : Prop := (∀ (r : ℕ → ℕ → Prop) (p : List ℕ) (W : List (List ℕ)),
  (∀ x, ¬r x x) → (∀ {x y z}, r x y → r y z → r x z) →
  p.Nodup → W.Nodup →
  (∀ w, w ∈ W ↔ w.Perm p ∧ ∀ x ∈ w, ∀ y ∈ w, r x y → w.idxOf x < w.idxOf y) →
  ∀ x ∈ p, ∀ y ∈ p, x ≠ y → ∀ k : ℕ, 1 < k →
  let c := fun i => W.countP fun w => decide (w.idxOf y = w.idxOf x + i)
  c (k-1) * c (k+1) ≤ c k ^ 2) →
∀ (d : List ℕ) (W : List (List ℕ)), (∀ i (a : i < d.length), d[i] < 2^i) →
  (∀ i (a : i < d.length) j (b : j < d.length), d[j].testBit i = true →
    ∀ k, d[i].testBit k = true → d[j].testBit k = true) →
  W.Nodup → (∀ w, w ∈ W ↔ w.Perm (List.range d.length) ∧
    ∀ i (a : i < d.length) j, d[i].testBit j = true → w.idxOf j < w.idxOf i) → (∀ i j, i < j → j < d.length →
    300000000 * W.countP (fun w => decide (w.idxOf j < w.idxOf i)) ≤ 100000003 * W.length) →
  ∀ i, i < d.length →
  let h := ((((W.map fun w => (w.idxOf i : ℤ)+1).sum : ℤ) : ℚ) / ((W.length : ℤ) : ℚ)) - ((i : ℚ)+1);
  -(211/125) ≤ h ∧ h ≤ 211/125

def H3 : Prop := let L:=List ℕ;
let P (d:L)(s:List L):=
  let n:=d.length;
  (∀i (a:i<n),d[i]<2^i)∧
(∀i (a:i<n) j (b:j<n),d[j].testBit i=true→∀k,d[i].testBit k=true→d[j].testBit k=true)∧
s.Nodup∧(∀w,w∈s↔w.Perm (List.range n)∧∀i (a:i<n) j,d[i].testBit j=true→w.idxOf j<w.idxOf i)∧
∀i j,i<j→j<n→300000000*s.countP (fun w=>decide (w.idxOf j<w.idxOf i))≤100000003*s.length;
(∀(r:ℕ→ℕ→Prop)(p:L)(s:List L),(∀x,¬r x x)→(∀{x y z},r x y→ r y z→ r x z)→p.Nodup→s.Nodup→
(∀w,w∈s↔w.Perm p∧∀x∈w,∀y∈w,r x y→w.idxOf x<w.idxOf y)→
∀x∈p,∀y∈p,x≠y→∀k:ℕ,1<k→let c i:=s.countP fun w=>decide (w.idxOf y=w.idxOf x+i)
  c (k-1)*c (k+1)≤c k^2)→
(∀d s,P d s→∀i,i<d.length→let b:=(((s.map fun w=>(w.idxOf i:ℤ)+1).sum:ℤ):ℚ)/((s.length:ℤ):ℚ)-((i:ℚ)+1); -(211/125)≤b∧b≤211/125)→
∀d s,P d s→3≤d.length→(∃e:L,d=e++[2^e.length-1])→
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
1000000*(6*27345*h (j-1))≤1000000*(6*(20000*(j:ℤ)+60948)*N+6*7345*m c+27345*(if w<3 then 0 else 5*((w:ℤ)+3))*(s.countP (fun e=>@decide _ (Nat.decLt (e.findIdx fun i=>decide (n-1 ≤ i)) (r c e))):ℤ))+3*6*27345*N)

def H4 : Prop := (∀ (d : List ℕ) (W : List (List ℕ)), (∀ i (a : i < d.length), d[i] < 2^i) →
  (∀ i (a : i < d.length) j (b : j < d.length), d[j].testBit i = true →
    ∀ k, d[i].testBit k = true → d[j].testBit k = true) →
  W.Nodup → (∀ w, w ∈ W ↔ w.Perm (List.range d.length) ∧
    ∀ i (a : i < d.length) j, d[i].testBit j = true → w.idxOf j < w.idxOf i) → (∀ i j, i < j → j < d.length →
    300000000 * W.countP (fun w => decide (w.idxOf j < w.idxOf i)) ≤ 100000003 * W.length) →
  let c := fun (k : ℕ) => ∃ (i j : ℕ) (u : j < d.length), i < k ∧ k ≤ j ∧ d[j].testBit i = false
  c 1 → c 3 → False) →
∀ (P : Type) [Fintype P] [PartialOrder P], (∃ a b : P, ¬a ≤ b ∧ ¬b ≤ a) →
  let S := Finset.univ.filter (fun f : P ≃ Fin (Fintype.card P) => StrictMono f)
  0 < S.card ∧ ∃ x y : P, x ≠ y ∧
    S.card ≤ 3 * (S.filter fun f => f x < f y).card ∧
    3 * (S.filter fun f => f x < f y).card ≤ 2 * S.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_1_3_2_3_conjecture_R4.H1 := by
  intro ks shift facts count exclude
  apply count
  intro d s t u nd enumeration rare c left right
  refine exclude (facts ks ?_) d s ⟨t,u,nd,enumeration,rare⟩ left right
  rintro x y ⟨a,f,m,j,q⟩
  exact shift ks x y a f m j q
end OMA.R_wp_1_3_2_3_conjecture_R4_H1_R1
