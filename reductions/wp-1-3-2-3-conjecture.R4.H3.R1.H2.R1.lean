import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H3_R1
import Mathlib
/- 按补入 100 个最大元后的前驱集编码作字典序分割。 -/
namespace OMA.R_wp_1_3_2_3_conjecture_R4_H3_R1_H2_R1
open scoped Classical
def H1 : Prop := let L:=List ℕ;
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
[0,0,1,1,7,3,23,31,87,2,0,0,0] ≤ v → v < [0,0,1,1,7,3,31,13,141,0,0,0,0] → False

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
[0,0,1,1,7,3,31,13,141,0,0,0,0] ≤ v → v < [0,0,1,1,7,3,31,23,23,23,0,0,0] → False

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
[0,0,1,1,7,3,31,23,23,23,0,0,0] ≤ v → v < [0,0,1,1,7,3,31,23,127,13,0,0,0] → False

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
[0,0,1,1,7,3,31,23,127,13,0,0,0] ≤ v → v < [0,0,1,1,7,3,31,31,95,0,0,0,0] → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_1_3_2_3_conjecture_R4_H3_R1.H2 := by
  intro p1 p2 p3 p4 P d W t c a b
  intro v low high
  rcases lt_or_ge v [0,0,1,1,7,3,31,13,141,0,0,0,0] with h|l1
  · exact p1 P d W t a b low h
  rcases lt_or_ge v [0,0,1,1,7,3,31,23,23,23,0,0,0] with h|l2
  · exact p2 P d W t a b l1 h
  rcases lt_or_ge v [0,0,1,1,7,3,31,23,127,13,0,0,0] with h|l3
  · exact p3 P d W t a b l2 h
  exact p4 P d W t a b l3 high
end OMA.R_wp_1_3_2_3_conjecture_R4_H3_R1_H2_R1
