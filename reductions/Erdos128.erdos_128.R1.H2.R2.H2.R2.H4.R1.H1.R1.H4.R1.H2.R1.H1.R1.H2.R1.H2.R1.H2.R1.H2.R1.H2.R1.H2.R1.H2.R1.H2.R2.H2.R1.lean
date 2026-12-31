import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-! Neighbors of a third vertex exclude a rectangle of edges inside a cycle neighborhood union. -/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.CliqueFree 3 → ∀ a c w,
    let F := fun v => (G.neighborSet v).toFinset
    let L := F a ∪ F c
    (G.induce (↑L : Set V)).edgeSet.ncard + #((L \ F a) ∩ F w) * #((L \ F c) ∩ F w) ≤
      (#L - (G.neighborSet a).ncard) * (#L - (G.neighborSet c).ncard)

def H2 : Prop :=
 ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V),
 let n:=Fintype.card V
 let q:=n^2
 let t A:ℤ:=(n/2:ℕ)-#A
 let N:=G.neighborSet
 let F:=fun v=>(N v).toFinset
 let d v:=(N v).ncard
 let J:=G.Adj
 let m:=∑ v, d v^2
 let e:=G.edgeSet.ncard
 let E S:=(G.induce S).edgeSet.ncard
 let U u v:=N u∪N v
 let R u v:=Set.univ\U u v
 G.CliqueFree 3→16≤n→¬ G.Colorable 4→
 934*q<10000*e→
 2*m≤n*e→11240*m+931*n^3<14163*n*e→
 (∀ I, G.IsIndepSet I→8*I.ncard<3*n∧2*n*(n-I.ncard)^2<25*(n-2*I.ncard)*e)→
 (¬ ∃ φ:V→Fin 5, ∀ x y, J x y→φ x+1=φ y ∨ φ y+1=φ x)→
 (∀ x y, ¬ J x y→2*(U x y).ncard<n)→
 (∃ a b c, a≠b∧a≠c∧b≠c∧¬ J a b∧¬ J a c∧¬ J b c∧n≤2*(U a b∪N c).ncard)→
 10*n*e<6*m+n^3→
 3*n*m+8*e^2<2*q*e+6*(∑ v, d v^3)→
 (∀ v,4*E (Set.univ\N v)<(n-1-d v)*(n-2*d v)∧16*d v<5*n)→(∃ v, 4*d v≤n)→
 (∀ S,n≤2*S.ncard→2*S.ncard^2<25*E S)→
 (∀ x y, ¬ (G.induce (R x y)).Colorable 2)→
 (∃ u v, J u v∧d u≤d v∧41*n<250*d u∧4*e≤n*(d u+d v)∧2*(d u+d v)≤n∧
 (∀ x y, J x y→d x+d y≤d u+d v)∧625*(R u v).ncard<392*n∧
 1000*E (R u v)<47*q∧3*q<400*E (U u v)∧250*E (U u v)<11*q)→
 (∃ a b c z, a≠c∧b≠z∧J a b∧J b c∧J c z∧J z a∧
 n≤8*(N a∩N c).ncard∧
 let L:=F a∪F c
 let R:=F b∪F z
 let I:=F a∩F c
 let X:Finset _:={I,F a,F c}
 let Q (A B:Finset V) (h:ℤ):=
  let C:=univ\(A∪B)
  let f (i j:ℕ):ℤ:=#(G.edgeFinset.filter fun x=>#(x.toFinset∩B)=i∧#(x.toFinset∩C)=j)
  let w (r:ℕ):ℤ:=r.descFactorial (min r 2)
  let u:=w #B
  let v:=w #C
  let p (k:ℤ):=
   let j:=t A-k
   let b:=k*max ((#B:ℤ)-1) 1
   let c:=j*max ((#C:ℤ)-1) 1
   ((if A∈X then 0 else f 0 0)*u+(if A=I∧B=L\I then 0 else f 1 0)*b+f 2 0*k*(k-1))*v+(f 0 1*u+f 1 1*b)*c+f 0 2*u*j*(j-1)
  let d:=p 1+p (-1)-2*p 0
  let k:=if 0<d then min h (max 0 ((d-(p 1-p 0)-1)/d)) else if p 0≤p h then 0 else h
  ((q/50+1:ℕ):ℤ)*(u*v)≤p k
 let D A B:=Q A B (min (#B:ℤ) (t A))
 (∀ w,E ↑L+#((L\F a)∩F w)*#((L\F c)∩F w)≤(#L-d a)*(#L-d c))∧E ↑R≤(#R-d b)*(#R-d z)∧
 (∀ A∈{L,R}∪X,Q A ∅ 0)∧
 (∀ A∈X, Q A (L\A) #(L\A)∧D A R)∧D L R∧D R L)→
 ∃ S:Set V, n≤2*S.ncard+1∧50*E S≤q

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro hRectangle hFinish V _ _ G
  classical
  dsimp only
  intro hTF hn hNot4 heLow _heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hLowDeg hDensity hR hMaxEdge hCycle
  apply hFinish V G hTF hn hNot4 heLow hMoment hMomentSharp hIndep hNotC5 hUnion
    hTriple hWalk hCubic hDelete hLowDeg hDensity hR hMaxEdge
  obtain ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, _hLeftCap, hRightCap, hTests⟩ :=
    hCycle
  refine ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg,
    hRectangle V G hTF a c, hRightCap, ?_⟩
  simp only [Finset.insert_union, Finset.singleton_union]
  exact hTests

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
