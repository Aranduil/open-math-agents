import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the smaller residual degree cap in the cubic bound and round the square penalty on each edge. -/

open Finset Fintype
open scoped Classical
open Finset renaming filter → φ
open Set renaming ncard → ν

open SimpleGraph renaming CliqueFree → κ, IsIndepSet → ι, Colorable → χ, Coloring → Γ,
  edgeSet → ε, induce → γ, neighborSet → N₀

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (f : V → Fin 4) (K : Fin 4 → ℕ) (d : V → ℕ) (u : ℕ) (t : Fin 4 → ℕ),
    let a x y := if A x y then 1 else 0
    let F i := univ.filter (f · = i)
    let p i j := ∑ x ∈ F i, ∑ y ∈ F j, a x y
    let z := p 2 3
    (∀ x, d x ≤ K (f x)) →
    (∀ x ∈ F 2, d x + (∑ y ∈ F 3, a x y) ≤ K 2) →
    (∀ y ∈ F 3, d y + (∑ x ∈ F 2, a x y) ≤ K 3) →
    (∀ x y, A x y → u ≤ d x + d y) →
    (∑ x, d x^3) + (∑ i, (2*K i+t i)*t i*(∑ x ∈ F i, d x))
      + z*(((u-t 2-t 3)^2+1)/2) ≤
    ∑ i, ((K i+2*t i)*(∑ x ∈ F i, d x^2)+K i*t i^2*(F i).card)

def H2 : Prop :=
∀(V:Type)[Fintype V](G:SimpleGraph V)u v(c:Γ G (Fin 4)),let n:=card V;let w:=n^2;let e:=ν (ε G);let U a:=(n-1-a)*(n-2*a);let A:=G.Adj;let N:=N₀ G;let d:=ν∘N;let E S:=ν (ε (γ S G));let B:=c.colorClass;let s:=ν∘B;let F i:=φ (c ·=i) univ;let b x i:=#{y∈F i|A x y};let p i j:=∑x∈F i,b x j;let q i:=∑j,p i j;let M i:=∑x∈F i,d x^2;let z:=p 2 3;let I:=M 2+M 3;let r:=s 2+s 3;let P i:=p i 2+p i 3;let j x i:=x/s i*(x+x%s i)+x%s i;let T:=∑x,d x^3;let D:=∑i,M i;let m:=s 0+s 1;let l:=(n-1)/2;let t:=2*l-m;let Q:=q 2+q 3;let f:=l+1;let Y:=(2*t-f)*z⊓(t^2*r+I-2*t*Q-(j (t*s 2-q 2-z) 2+j (t*s 3-q 3-z) 3));let k:=r-1;let K b i:=if i<2 then s (1-i) else b;let L:=23*n/200+1;let C i j:=m⊓(K k i+K k j);let X i:=∑j,C i j*p i j
 κ G 3→12≤n→w<8*e→25*e<4*w→n*e≤2*D→11240*D+931*n^3<14163*n*e→(∀I,ι G I→5*ν I<2*n)→¬χ G 3→(∀x y,¬A x y→let W:=N x∪N y;ν W≤l∧2*(n-ν W)^2<25*E Wᶜ)→10*n*e<6*D+n^3→3*n*D+8*e^2<2*w*e+6*T→(∀x,4*E (N x)ᶜ<U (d x)∧L≤d x)→(∃x,1000*d x<313*n)→(∀x y,A x y→let k:=d x+d y;l<k∧500*k<361*n∧k≤ m)→A u v→1000*z<43*w→(f*z+I+L*(t*r-Q-2*z)≤t*Q∧j z 2+j z 3≤Y∧∀k a b c d,(k*f*z+c*a*s 2+d*b*s 3-(a+b)*z-k*(c*q 2+d*q 3))^2≤(Y+c^2*s 2+d^2*s 3-2*(c+d)*z)*(k^2*I+a^2*s 2+b^2*s 3-2*k*(a*q 2+b*q 3)))→(∃a b c,¬A a b∧¬A a c∧¬A b c∧l<ν (N a∪N b∪N c))→(16≤n→∃a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→(∀x∈B 2∪B 3,d x+ν (N x∩(B 2∪B 3))≤t)→B 0=N u→B 1=N v→(∀S,n/2≤ν S→w<50*E S)→(∀i,L*s i≤q i∧s i*K k i≥q i∧M i+L*K k i*s i≤(L+K k i)*q i∧s i*M i≥q i^2)→(∀a:_→ℕ,T+(∑i,(2*K t i+a i)*a i*q i)+z*(((f-a 2-a 3)^2+1)/2)≤∑i,((K t i+2*a i)*M i+K t i*a i^2*s i))→(∀i≥2,s i*k≥q i+P i)→(∀i<2,(∀j≥2,let k:=s j*(l-K k i);p i j+z≤k∧(s i+s j≥n/2→w+50*z<50*k))∧let j:=P (1-i)+z;4*j<U (s i)∧2*(n-s i)^2<25*j)→(∀w:_→ℚ,(∀j,0≤w j∧w j≤1)→↑(n/2)≤∑i,↑(s i)*w i→↑n^2<25*∑i,∑j,↑(p i j)*w i*w j)→2*(D+(j z 2+j z 3-(2*k-m)*z))≤∑i,X i→(∀x i j,s i*s j≥p i j+b x i*b x j)→(∀i j,s j*q i+s i*q j≤l*(s i*s j-p i j)+C i j*p i j+∑x,b x i*b x j)→(∀i,let a:=s i;let t:=n-a;let Q:=q i;let Z:=t*Q+a*2*e;(i<2→Z≤l*t*a+m*Q)∧t*(Z+l*Q+M i)+Q^2≤t*(l*t*a+2*X i+a*Q))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro budget finish V _ G u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub hcomp hlow
    heavy huv hcap hweighted htri hcycle strongCap hB0 hB1 hhalf hrows _hTupper
    hremrow hb hcut hCap rectangle overlap anchor
  let n := Fintype.card V
  let N := G.neighborSet
  let d (x : V) := ν (N x)
  let B := c.colorClass
  let s (i : Fin 4) := ν (B i)
  let R := B 2 ∪ B 3
  let F (i : Fin 4) := univ.filter (fun x : V => c x = i)
  let l := (n-1)/2
  let m := s 0 + s 1
  let t := 2*l-m
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  have fiberCard (i : Fin 4) : (F i).card = s i := by
    have h : (B i).toFinset = F i := by
      ext x
      rw [Set.mem_toFinset, mem_filter, and_iff_right (mem_univ _)]
      rfl
    rw [← h, ← Set.ncard_eq_toFinset_card']
  have adjCount (x : V) (i : Fin 4) :
      (∑ y ∈ F i, a x y) = ν (N x ∩ B i) := by
    rw [← card_filter, Set.ncard_eq_toFinset_card']
    congr 1
    ext y
    simp only [F, mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_inter_iff]
    change (c y = i ∧ G.Adj x y) ↔ (G.Adj x y ∧ c y = i)
    exact and_comm
  have cap2 (x : V) (hx : x ∈ F 2) : d x + (∑ y ∈ F 3, a x y) ≤ t := by
    have hxR : x ∈ R := Set.mem_union_left _ ((mem_filter.mp hx).2)
    have hinc : ν (N x ∩ B 3) ≤ ν (N x ∩ R) :=
      Set.ncard_le_ncard (fun _ hy => ⟨hy.1, Set.mem_union_right _ hy.2⟩)
    have hr := strongCap x hxR
    rw [adjCount]
    exact (Nat.add_le_add_left hinc _).trans hr
  have cap3 (y : V) (hy : y ∈ F 3) : d y + (∑ x ∈ F 2, a x y) ≤ t := by
    have hyR : y ∈ R := Set.mem_union_right _ ((mem_filter.mp hy).2)
    have hinc : ν (N y ∩ B 2) ≤ ν (N y ∩ R) :=
      Set.ncard_le_ncard (fun _ hx => ⟨hx.1, Set.mem_union_left _ hx.2⟩)
    have hr := strongCap y hyR
    have hcomm : (∑ x ∈ F 2, a x y) = ∑ x ∈ F 2, a y x :=
      sum_congr rfl fun x _ => if_congr (G.adj_comm x y) rfl rfl
    rw [hcomm, adjCount]
    exact (Nat.add_le_add_left hinc _).trans hr
  let p (i j : Fin 4) := ∑ x ∈ F i, ∑ y ∈ F j, a x y
  have adjacent (x y : V) (h : G.Adj x y) : (n-1)/2+1 ≤ d x+d y := by
    have hxy := (heavy x y h).1
    exact Nat.succ_le_of_lt hxy
  let q (i : Fin 4) := ∑ j, p i j
  let M (i : Fin 4) := ∑ x ∈ F i, d x^2
  have degreeSum (x : V) : (∑ y, a x y) = d x := by
    unfold a d N
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree,
      SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have row (i : Fin 4) : q i = ∑ x ∈ F i, d x := by
    unfold q p
    rw [sum_comm]
    exact sum_congr rfl fun x _ =>
      (sum_fiberwise_of_maps_to (g := c) (s := univ) (t := univ) (by simp) (a x)).trans (degreeSum x)
  let K (i : Fin 4) := if i < 2 then s (1-i) else t
  have du : d u = s 0 := congrArg Set.ncard hB0.symm
  have dv : d v = s 1 := congrArg Set.ncard hB1.symm
  have degreeCap (x : V) (i : Fin 4) (hx : c x = i) : d x ≤ K i := by
    fin_cases i
    · have hux : G.Adj u x := by
        change x ∈ G.neighborSet u
        rw [← hB0]
        exact hx
      have h : d u+d x ≤ d u+d v := (heavy u x hux).2.2
      change d x ≤ s 1
      omega
    · have hvx : G.Adj v x := by
        change x ∈ G.neighborSet v
        rw [← hB1]
        exact hx
      have h : d v+d x ≤ d u+d v := (heavy v x hvx).2.2
      change d x ≤ s 0
      omega
    · exact (Nat.le_add_right ..).trans (cap2 x (mem_filter.mpr ⟨mem_univ _, hx⟩))
    · exact (Nat.le_add_right ..).trans (cap3 x (mem_filter.mpr ⟨mem_univ _, hx⟩))
  have heavy' (x y : V) (h : G.Adj x y) :
      l < d x+d y ∧ 500*(d x+d y)<361*n ∧ d x+d y ≤ m := by
    change l < d x+d y ∧ 500*(d x+d y)<361*n ∧ d x+d y ≤ s 0+s 1
    rw [← du, ← dv]
    exact heavy x y h
  have cubic (a : Fin 4 → ℕ) := budget V G.Adj c K d (l+1) a
    (fun x => degreeCap x (c x) rfl) cap2 cap3 adjacent
  have cubic' (a : Fin 4 → ℕ) :
      (∑ x, d x^3) + (∑ i, (2*K i+a i)*a i*q i) +
        p 2 3*(((l+1-a 2-a 3)^2+1)/2) ≤
      ∑ i, ((K i+2*a i)*(∑ x ∈ F i, d x^2)+K i*a i^2*s i) := by
    simpa only [row, ← fiberCard] using cubic a
  unfold H2 at finish
  dsimp only at finish
  simp only [Finset.card_filter] at finish hcap hweighted hrows hremrow hb hcut hCap rectangle overlap anchor
  exact finish V G u v c hTF hn hlo hhi hD (by simpa only [Nat.mul_assoc] using hm) hAlpha hnot3 hpair
    (by simpa only [Nat.mul_assoc] using hquad) hcub hcomp hlow heavy' huv hcap hweighted
    htri hcycle strongCap hB0 hB1 hhalf hrows cubic' hremrow hb hcut hCap rectangle overlap anchor

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
