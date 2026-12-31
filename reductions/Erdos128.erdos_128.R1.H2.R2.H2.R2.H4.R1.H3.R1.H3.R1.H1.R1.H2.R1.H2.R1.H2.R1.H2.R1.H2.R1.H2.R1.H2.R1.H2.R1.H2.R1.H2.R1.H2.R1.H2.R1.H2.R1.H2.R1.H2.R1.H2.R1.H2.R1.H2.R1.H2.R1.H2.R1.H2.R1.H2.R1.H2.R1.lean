import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Subtract a balanced integer lower bound on the squared unused capacity in each residual class. -/

open Finset Fintype
open scoped Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Set (ncard)

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S T : Finset V) (A : V → V → Prop) [DecidableRel A]
    (d : V → ℕ) (K J u : ℕ),
    let f x := ∑ y ∈ T, if A x y then 1 else 0
    let g y := ∑ x ∈ S, if A x y then 1 else 0
    let z := ∑ x ∈ S, f x
    let h := K+J-u
    let B x a := x/a*(x+x%a)+x%a
    let Q := ∑ x ∈ S, d x
    let R := ∑ y ∈ T, d y
    let M := (∑ x ∈ S, d x^2)+(∑ y ∈ T, d y^2)
    let C := (∑ x ∈ S, (K-d x)^2)+(∑ y ∈ T, (J-d y)^2)
    let L := B (K*S.card-Q-z) S.card+B (J*T.card-R-z) T.card
    (∀ x ∈ S, ∀ y ∈ T, A x y → u ≤ d x+d y) →
    (∀ x ∈ S, d x+f x ≤ K) → (∀ y ∈ T, d y+g y ≤ J) →
    ∀ v a b : ℕ,
      (v*u-a-b)^2*z^2 ≤ min (h*z) (C-L) * (v^2*M+a^2*S.card+b^2*T.card-2*v*(a*Q+b*R))

def H2 : Prop :=
∀(V:Type)[Fintype V](G:SimpleGraph V)u v(c:G.Coloring (Fin 4)),let n:=card V;let w:=n^2;let e:=G.edgeSet.ncard;let U a:=(n-1-a)*(n-2*a);let A:=G.Adj;let N:=G.neighborSet;let d:=ncard∘N;let E S:=(G.induce S).edgeSet.ncard;let B:=c.colorClass;let s:=ncard∘B;let F i:=univ.filter (c ·=i);let b x i:=#{y∈F i|A x y};let p i j:=∑x∈F i,b x j;let q i:=∑j,p i j;let M i:=∑x∈F i,d x^2;let z:=p 2 3;let I:=M 2+M 3;let r:=s 2+s 3;let P i:=p i 2+p i 3;let j x i:=x/s i*(x+x%s i)+x%s i;let T:=∑x,d x^3;let D:=∑i,M i;let m:=s 0+s 1;let l:=(n-1)/2;let t:=2*l-m;let Q:=q 2+q 3;let k:=r-1;let K i:=if i<2 then s (1-i) else k;let L:=23*n/200+1;let C i j:=m⊓(K i+K j);let X i:=∑j,C i j*p i j
 G.CliqueFree 3→12≤n→w<8*e→25*e<4*w→n*e≤2*D→11240*D+931*n^3<14163*n*e→(∀I,G.IsIndepSet I→5*ncard I<2*n)→¬G.Colorable 3→(∀x y,¬A x y→let W:=N x∪N y;let a:=W.ncard;a≤l∧2*(n-a)^2<25*E Wᶜ)→10*n*e<6*D+n^3→3*n*D+8*e^2<2*w*e+6*T→(∀x,4*E (N x)ᶜ<U (d x)∧L≤d x)→(∃x,1000*d x<313*n)→(∀x y,A x y→let k:=d x+d y;l<k∧500*k<361*n∧k≤d u+d v)→A u v→1000*z<43*w→((l+1)*z+I+L*(t*r-Q-2*z)≤t*Q∧∀k a b,(k*(l+1)-a-b)^2*z^2≤((2*t-l-1)*z⊓(t^2*r+I-2*t*Q-(j (t*s 2-q 2-z) 2+j (t*s 3-q 3-z) 3)))*(k^2*I+a^2*s 2+b^2*s 3-2*k*(a*q 2+b*q 3)))→(∃a b c,¬A a b∧¬A a c∧¬A b c∧l<(N a∪N b∪N c).ncard)→(16≤n→∃a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→(∀x∈B 2∪B 3,d x+(N x∩(B 2∪B 3)).ncard≤t)→B 0=N u→B 1=N v→(∀S,n/2≤S.ncard→w<50*E S)→(∀i,L*s i≤q i∧s i*K i≥q i∧M i+L*K i*s i≤(L+K i)*q i∧s i*M i≥q i^2)→(∀a:_→ℕ,T+(∑i,(2*K i+a i)*a i*q i)+z*(l+1-a 2-a 3)^2/2≤∑i,((K i+2*a i)*M i+K i*a i^2*s i))→(∀i≥2,s i*k≥q i+P i)→(∀i<2,(∀j≥2,let k:=s j*(l-K i);p i j+z≤k∧(s i+s j≥n/2→w+50*z<50*k))∧let j:=P (1-i)+z;4*j<U (s i)∧2*(n-s i)^2<25*j)→(∀w:_→ℚ,(∀j,0≤w j∧w j≤1)→↑(n/2)≤∑i,↑(s i)*w i→↑n^2<25*∑i,∑j,↑(p i j)*w i*w j)→2*(D+(j z 2+j z 3-(2*k-m)*z))≤∑i,X i→(∀x i j,s i*s j≥p i j+b x i*b x j)→(∀i j,s j*q i+s i*q j≤l*(s i*s j-p i j)+C i j*p i j+∑x,b x i*b x j)→(∀i,let a:=s i;let t:=n-a;let Q:=q i;let Z:=t*Q+a*2*e;let Y:=l*t*a;(i<2→Z≤Y+m*Q)∧t*(Z+l*Q+M i)+Q^2≤t*(Y+2*X i+a*Q))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro budget finish V _ G u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub hcomp hmin hlow
    heavy huv hcap hweighted htri hcycle strongCap hB0 hB1 hhalf hrows hTupper
    hremrow hb hc hcut hCap moment rectangle overlap anchor
  let n := Fintype.card V
  let N := G.neighborSet
  let d (x : V) := (N x).ncard
  let B := c.colorClass
  let s (i : Fin 4) := (B i).ncard
  let r := s 2 + s 3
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
      (∑ y ∈ F i, a x y) = (N x ∩ B i).ncard := by
    rw [← card_filter, Set.ncard_eq_toFinset_card']
    congr 1
    ext y
    simp only [F, mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_inter_iff]
    change (c y = i ∧ G.Adj x y) ↔ (G.Adj x y ∧ c y = i)
    exact and_comm
  have cap2 (x : V) (hx : x ∈ F 2) : d x + (∑ y ∈ F 3, a x y) ≤ t := by
    have hxR : x ∈ R := Set.mem_union_left _ ((mem_filter.mp hx).2)
    have hinc : (N x ∩ B 3).ncard ≤ (N x ∩ R).ncard :=
      Set.ncard_le_ncard (fun _ hy => ⟨hy.1, Set.mem_union_right _ hy.2⟩)
    have hr := strongCap x hxR
    rw [adjCount]
    exact (Nat.add_le_add_left hinc _).trans hr
  have cap3 (y : V) (hy : y ∈ F 3) : d y + (∑ x ∈ F 2, a x y) ≤ t := by
    have hyR : y ∈ R := Set.mem_union_right _ ((mem_filter.mp hy).2)
    have hinc : (N y ∩ B 2).ncard ≤ (N y ∩ R).ncard :=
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
  let z := p 2 3
  let J (i : Fin 4) := z/s i*(z+z%s i)+z%s i
  let L := 23*n/200+1
  have degreeSum (x : V) : (∑ y, a x y) = d x := by
    unfold a d N
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree,
      SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have row (i : Fin 4) : q i = ∑ x ∈ F i, d x := by
    unfold q p
    rw [sum_comm]
    exact sum_congr rfl fun x _ =>
      (sum_fiberwise_of_maps_to (g := c) (s := univ) (t := univ) (by simp) (a x)).trans (degreeSum x)
  have squareCap (i : Fin 4) (bound : ∀ x ∈ F i, d x ≤ t) :
      (∑ x ∈ F i, (t-d x)^2) + 2*t*q i = t^2*s i+M i := by
    rw [row, mul_sum, ← sum_add_distrib, ← fiberCard]
    unfold M
    have constSum : (∑ _ ∈ F i, t^2) = (F i).card*t^2 := by simp
    rw [Nat.mul_comm (t^2), ← constSum, ← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have eq : t-d x+d x = t := Nat.sub_add_cancel (bound x hx)
    have eqInt : (↑(t-d x) : ℤ)+(d x : ℤ) = t := by exact_mod_cast eq
    exact_mod_cast (show (↑(t-d x) : ℤ)^2 + 2*(t : ℤ)*d x =
        (t : ℤ)^2+(d x : ℤ)^2 by
      rw [← eqInt]
      ring)
  have C : (∑ x ∈ F 2, (t-d x)^2)+(∑ x ∈ F 3, (t-d x)^2) =
      t^2*(s 2+s 3)+(M 2+M 3)-2*t*(q 2+q 3) := by
    have a := squareCap 2 (fun x hx => (Nat.le_add_right ..).trans (cap2 x hx))
    have b := squareCap 3 (fun x hx => (Nat.le_add_right ..).trans (cap3 x hx))
    have add := congrArg₂ (·+·) a b
    have eq : (∑ x ∈ F 2, (t-d x)^2)+(∑ x ∈ F 3, (t-d x)^2)+2*t*(q 2+q 3) =
        t^2*(s 2+s 3)+(M 2+M 3) := by
      calc
        _ = _ + _ := by
          rw [mul_add]
          ac_rfl
        _ = _ := add.trans (by ring)
    exact Nat.eq_sub_of_add_eq eq
  have newBounds : let j (x a : ℕ) := x/a*(x+x%a)+x%a
      ∀ v b c : ℕ,
        (v*(l+1)-b-c)^2*z^2 ≤ min ((2*t-l-1)*z)
          (t^2*(s 2+s 3)+(M 2+M 3)-2*t*(q 2+q 3)-
            (j (t*s 2-q 2-z) (s 2)+j (t*s 3-q 3-z) (s 3))) *
          (v^2*(M 2+M 3)+b^2*s 2+c^2*s 3-2*v*(b*q 2+c*q 3)) := by
    dsimp only
    have h := budget V (F 2) (F 3) G.Adj d t t (l+1)
      (fun x _ y _ hxy => adjacent x y hxy) cap2 cap3
    dsimp only at h
    rw [fiberCard 2, fiberCard 3, show t+t-(l+1) = 2*t-l-1 by omega, C] at h
    simpa only [← row 2, ← row 3] using h
  unfold H2 at finish
  dsimp only at finish
  simp only [Finset.card_filter] at finish rectangle overlap hcap hweighted hrows hTupper hremrow hb hc hcut hCap moment anchor
  apply finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub (fun x => ⟨hcomp x, hmin x⟩)
    hlow heavy huv hcap ⟨hweighted.2.2, newBounds⟩
    htri hcycle strongCap hB0 hB1 hhalf (fun i => ⟨(hrows i).1, (hrows i).2.1, (hrows i).2.2, moment i⟩)
    hTupper hremrow (fun i hi => ⟨hb i hi, hc i hi⟩) hcut hCap
    rectangle overlap anchor

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
