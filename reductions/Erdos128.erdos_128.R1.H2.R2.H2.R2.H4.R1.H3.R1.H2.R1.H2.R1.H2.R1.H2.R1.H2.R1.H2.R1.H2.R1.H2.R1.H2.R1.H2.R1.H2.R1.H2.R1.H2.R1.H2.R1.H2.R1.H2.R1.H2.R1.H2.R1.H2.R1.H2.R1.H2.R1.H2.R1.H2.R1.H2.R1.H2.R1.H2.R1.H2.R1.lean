import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Project the affine moment and cut inequalities onto the nine block sizes and
ordered block edge counts. -/

open scoped BigOperators Finset
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three)


namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V  →  I),
  let S i := univ.filter fun x => f x = i
  let A i := #(S i)
  let p i j := ∑ y ∈ S j, #((S i).filter fun x => G.Adj x y)
  let T i := ∑ j, p j i
  let d x := (G.neighborSet x).ncard
  (∀ R : Finset I, (∑ i ∈ R, A i) = #(univ.filter fun x => f x ∈ R)) ∧
  (∀ R : Finset I, (∑ i ∈ R, ∑ j ∈ R, p i j) = 2*(G.induce {x | f x ∈ R}).edgeSet.ncard) ∧
  (∀ i j, p i j = p j i ∧ p i j ≤ A i*A j) ∧
  (∀ i, T i = ∑ x ∈ S i, d x) ∧
  (∑ i, T i) = 2*G.edgeSet.ncard ∧
  ∀ s : I  →  ℚ, (∑ i, (2*s i*T i-(s i)^2*A i)) ≤ ∑ x, (d x : ℚ)^2

def H2 : Prop :=
 ∀(n e D u v m:ℕ)(A:Fin 3×Fin 3 → ℕ)(p:Fin 3×Fin 3 → Fin 3×Fin 3 → ℕ),
 let I:=Fin 3×Fin 3;let a R:=∑i∈R,A i;let F j:=univ.filter fun i:I=>i.1=j;let K j:=univ.filter fun i:I=>i.2=j
 let C j:=a (F j);let B:=n^2;let k:=n/2;let L:=23*n/200+1;let M:=u+v
 let U (i:I):=if i.2=0 then v else if i.2=1 then u else min ((2*n-1)/5) (M-L)
 let w T R:=∑j∈R,∑i∈T,(p i j+p j i);let q i j:=w (F i) (F j)/2;let T i:=∑j,p j i
 let Z:=(2*B*e+(4*M+2)*D-(8*e^2+3*n*D+2*(n+1)*e+4*k*(M*e-D)))/2
 12≤n → (n%2=0∨21≤n) → B<8*e → 25*e<4*B → 3*B*(n+3*C 0)<100*(3*k-n)*e →
 C 2≤C 1 → C 1≤C 0 → n<5*C 2 → 3*n<10*C 1 → 5*C 0<2*n →
 a univ=n → a (K 0)=u → a (K 1)=v → 0<A (0,1) → 0<A (2,0) →
 n≤2*M → 500*M<361*n → L ≤ m → 1000*m<313*n →
 (∀z∈({u,v,m}:Finset ℕ),4*e<4*z*(M-z)+(n-1-z)*(n-2*z)) →
 n*e≤2*D → 10*n*e<6*D+n^3 → 3*n*D+8*e^2<2*B*e+6*Z → 11240*D+931*n^3<14163*n*e →
 (∑i,T i)=2*e → (∀i,L*A i≤T i∧T i≤U i*A i) →
 (∀i j,p i j=p j i∧p i j≤A i*A j∧(i.1=j.1∨(i.2=j.2∧i.2≠2) → p i j=0)) →
 500*(∑i∈K 2,∑j∈K 2,p i j)<43*B →
 (∀R, (∀i∈R,∀j∈R,p i j=0) → 5*a R<2*n) →
 2*(∑i∈(K 0)ᶜ,∑j∈(K 0)ᶜ,p i j)<(n-1-u)*(n-2*u) →
 2*(∑i∈(K 1)ᶜ,∑j∈(K 1)ᶜ,p i j)<(n-1-v)*(n-2*v) →
 (∀s:I → ℚ,(∑i,(2*s i*T i-(s i)^2*A i))≤(D:ℚ)) →
 (∀b r:I → ℚ,0≤b → (∑i,(3*b i^2*T i-2*b i^3*A i+(2*b i+L)*r i*(2*T i-(2*b i+r i)*A i)))≤(Z:ℚ)) →
 (∀i j,let a:=A i;let b:=A j;let r:=(if i=j then a else 0)+p j i
 let W i j:=min (U i*p j i) (A j*T i-L*(A i*A j-p j i))
 a*b*(k+1)+n*r+b*T i+a*T j≤n*(a*b)+r*(k+1)+(if i=j then T i else 0)+W i j+W j i+
 (∑l,min (A l*(a*b-p j i)) (min (b*p i l) (a*p j l)))) →
 (∀i j l,A l*p i j+A i*p j l+A j*p l i≤2*(A i*A j*A l)) →
 (∀T R r,Disjoint T R → (∀i∈R,∀j∈R,p i j=0) → 0<a R → r≤a R → a T+r=k →
 a R*B<25*(a R*(∑i∈T,∑j∈T,p i j)+r*w T R)) →
 q 0 1+q 0 2+q 1 2=e → (∀i j,i≠j → C j*B<50*(k-C i)*q i j) → False

section

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hOdd hLo hHi hDensity h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hAffine hComp huv hu hv hM hR htriple hC4 hBound hTriangle hCut
    hTotal hLower
  classical
  let I := Fin 3 × Fin 3
  let tag (x : V) : Fin 3 := if G.Adj u x then 0 else if G.Adj v x then 1 else 2
  let f (x : V) : I := (c x, tag x)
  let S (i : I) := univ.filter fun x => c x = i.1 ∧ tag x = i.2
  let A (i : I) := #(S i)
  let p (i j : I) := ∑ y ∈ S j, #((S i).filter fun x => G.Adj x y)
  let T (i : I) := ∑ j, p j i
  let a (R : Finset I) := ∑ i ∈ R, A i
  let F (j : Fin 3) := univ.filter fun i : I => i.1 = j
  let K (j : Fin 3) := univ.filter fun i : I => i.2 = j
  let W (R : Finset I) : Set V := {x | f x ∈ R}
  let d (x : V) := (G.neighborSet x).ncard
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let L := 23*n/200+1
  let M := d u+d v
  let U (i : I) := if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (M-L)
  have hS (i : I) : (univ.filter fun x => f x = i) = S i := by
    ext x
    simp only [f, S, mem_filter, mem_univ, true_and]
    exact Prod.ext_iff
  have hProj := h1 V I G f
  dsimp only at hProj
  simp only [hS] at hProj
  obtain ⟨hMass, hEdges, hSymCap, hDegree, hDegrees, hSecond⟩ := hProj
  have hMass' (R : Finset I) : a R = (W R).ncard := by
    have hFin : (↑(univ.filter fun x => f x ∈ R) : Set V) = W R := by
      ext x
      simp [W]
    change a R = _
    rw [← hFin, Set.ncard_coe_finset]
    exact hMass R
  have hColor (j : Fin 3) : W (F j) = {x | c x = j} := by ext x; simp [W, F, f]
  have hColorMass (j : Fin 3) : a (F j) = ({x | c x = j} : Set V).ncard := by
    rw [hMass', hColor]
  have hAll : a univ = n := by
    rw [hMass']
    simp [W, n]
  have hNo (x : V) (hx : G.Adj v x) : ¬G.Adj u x :=
    not_adj_of_cliqueFree_three htf huv hx
  have hK0 : W (K 0) = G.neighborSet u := by
    ext x
    simp only [W, K, mem_filter, mem_univ, true_and, f, Set.mem_ofPred_eq,
      SimpleGraph.mem_neighborSet, tag]
    by_cases hu' : G.Adj u x <;> by_cases hv' : G.Adj v x <;> simp [hu', hv']
  have hK1 : W (K 1) = G.neighborSet v := by
    ext x
    simp only [W, K, mem_filter, mem_univ, true_and, f, Set.mem_ofPred_eq,
      SimpleGraph.mem_neighborSet, tag]
    by_cases hx : G.Adj v x
    · simp [hx, hNo x hx]
    · by_cases hu' : G.Adj u x <;> simp [hu', hx]
  have hK2 : W (K 2) = Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by
    ext x
    by_cases hx : G.Adj u x <;> by_cases hy : G.Adj v x <;> simp [W, K, f, tag, hx, hy]
  have hKc (j : Fin 3) : W (K j)ᶜ = Set.univ \ W (K j) := by
    ext x
    simp [W]
  have hFloor (x : V) : L ≤ d x := by
    have hx := hdeg x
    change 23*n < 200*d x at hx
    dsimp [L]
    omega
  have hMax (x : V) : d x ≤ M-L := by
    have hx : 0 < (G.neighborSet x).ncard := by
      have := hFloor x
      change 0 < d x
      dsimp [L] at this
      omega
    obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp hx
    have hxy := (hsum x y hy).2
    change d x + d y ≤ M at hxy
    have := hFloor y
    omega
  have hBlockDegree (i : I) : L*A i ≤ T i ∧ T i ≤ U i*A i := by
    rw [show T i = ∑ x ∈ S i, d x from hDegree i]
    refine ⟨?_, ?_⟩
    · simpa [A, Nat.mul_comm] using
        (sum_le_sum (s := S i) fun x _ => hFloor x)
    · have hUpper (x : V) (hx : x ∈ S i) : d x ≤ U i := by
        have ht : tag x = i.2 := (mem_filter.mp hx).2.2
        by_cases hux : G.Adj u x
        · have h0 : i.2 = 0 := by simpa [tag, hux] using ht.symm
          have h := (hsum u x hux).2
          change d u + d x ≤ d u + d v at h
          simpa [U, h0] using (Nat.le_of_add_le_add_left h)
        · by_cases hvx : G.Adj v x
          · have h0 : i.2 = 1 := by simpa [tag, hux, hvx] using ht.symm
            have h := (hsum v x hvx).2
            change d v + d x ≤ d u + d v at h
            have hh : d x ≤ d u := by omega
            simpa [U, h0] using hh
          · have h0 : i.2 = 2 := by simpa [tag, hux, hvx] using ht.symm
            simp only [U, h0, show (2 : Fin 3) ≠ 0 by decide,
              show (2 : Fin 3) ≠ 1 by decide, if_false, le_min_iff]
            have h := hα (G.neighborSet x) (G.isIndepSet_neighborSet_of_triangleFree htf x)
            change 5*d x < 2*n at h
            exact ⟨by omega, hMax x⟩
      simpa [A, Nat.mul_comm] using (sum_le_sum (s := S i) hUpper)
  have hZero (i j : I) (h : i.1=j.1 ∨ (i.2=j.2 ∧ i.2≠2)) : p i j = 0 := by
    apply sum_eq_zero
    intro y hy
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx, hxy⟩ := mem_filter.mp hx
    obtain ⟨hxc, hxt⟩ := (mem_filter.mp hx).2
    obtain ⟨hyc, hyt⟩ := (mem_filter.mp hy).2
    rcases h with h | ⟨h, hne⟩
    · exact c.valid hxy (hxc.trans (h.trans hyc.symm))
    · have ht : tag x = tag y := hxt.trans (h.trans hyt.symm)
      have hz : tag x ≠ 2 := by simpa only [hxt] using hne
      have hcases (z : V) : tag z ≠ 2 → G.Adj u z ∨ G.Adj v z := by
        intro hz
        by_cases hu' : G.Adj u z <;> by_cases hv' : G.Adj v z <;>
          simp [tag, hu', hv'] at hz ⊢
      rcases hcases x hz with hux | hvx
      · have h0 : tag y = 0 := by simpa [tag, hux] using ht.symm
        have huy : G.Adj u y := by
          by_contra hn
          by_cases hvy : G.Adj v y <;> simp [tag, hn, hvy] at h0
        exact not_adj_of_cliqueFree_three htf hux hxy huy
      · have h1' : tag y = 1 := by simpa [tag, hNo x hvx, hvx] using ht.symm
        have hvy : G.Adj v y := by
          by_contra hn
          by_cases huy : G.Adj u y <;> simp [tag, hn, huy] at h1'
        exact not_adj_of_cliqueFree_three htf hvx hxy hvy
  have hIndep (R : Finset I) (h : ∀ i ∈ R, ∀ j ∈ R, p i j = 0) : 5*a R < 2*n := by
    rw [hMass']
    apply hα
    intro x hx y hy _ hxy
    have hy' : y ∈ S (f y) := by rw [← hS]; simp
    have hx' : x ∈ (S (f x)).filter (fun z => G.Adj z y) := by
      rw [← hS]
      simp [hxy]
    have hp := single_le_sum (f := fun y => #((S (f x)).filter fun z => G.Adj z y))
      (fun _ _ => Nat.zero_le _) hy'
    change _ ≤ p (f x) (f y) at hp
    have hpos := card_pos.mpr ⟨x, hx'⟩
    exact (Nat.ne_of_gt (hpos.trans_le hp)) (h (f x) hx (f y) hy)
  have hI (i j : I) : S i ∩ S j = if i=j then S i else ∅ := by
    by_cases hij : i=j
    · simp [hij]
    · rw [if_neg hij, eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hx, hy⟩ := mem_inter.mp hx
      rw [← hS] at hx hy
      exact hij (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2)
  have hICard (i j : I) : #(S i ∩ S j) = if i=j then A i else 0 := by
    rw [hI]
    split_ifs <;> simp [A]
  have hISum (i j : I) : (∑ x ∈ S i ∩ S j, d x) = if i=j then T i else 0 := by
    rw [hI]
    split_ifs
    · exact (hDegree i).symm
    · simp
  obtain ⟨x, hx⟩ := hmin
  have hColorMax : 5*a (F 0) < 2*n :=
    hIndep (F 0) fun i hi j hj => hZero i j (Or.inl (((mem_filter.mp hi).2).trans
      ((mem_filter.mp hj).2).symm))
  have hdU : a (K 0) = d u := by rw [hMass', hK0]
  have hdV : a (K 1) = d v := by rw [hMass', hK1]
  have hPos (i : I) (y : V) (h : f y = i) : 0 < A i := by
    apply card_pos.mpr
    rw [← hS]
    exact ⟨y, by simp [h]⟩
  have hPosU : 0 < A (0,1) := hPos _ u (by simp [f, tag, hu, G.adj_comm v u, huv])
  have hPosV : 0 < A (2,0) := hPos _ v (by simp [f, tag, hv, huv])
  refine h2 n e _ (d u) (d v) (d x) A p hn hOdd hLo hHi ?_ ?_ ?_ ?_ ?_
    hColorMax hAll hdU hdV hPosU hPosV (hsum u v huv).1 hM (hFloor x) hx ?_
    hD hquad hcub hmom hDegrees hBlockDegree ?_ ?_ hIndep ?_ ?_ ?_
    hAffine ?_ hTriangle hCut hTotal ?_
  · change 3*n^2*(n+3*a (F 0)) < 100*(3*(n/2)-n)*e
    rw [hColorMass]
    exact hDensity
  · change a (F 2) ≤ a (F 1)
    simpa only [hColorMass] using h21
  · change a (F 1) ≤ a (F 0)
    simpa only [hColorMass] using h10
  · change n < 5*a (F 2)
    rw [hColorMass]
    exact h2small
  · change 3*n < 10*a (F 1)
    rw [hColorMass]
    exact h1mid
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (hComp u).2
    · exact (hComp v).2
    · exact (hComp x).2
  · exact fun i j => ⟨(hSymCap i j).1, (hSymCap i j).2, hZero i j⟩
  · change 500*(∑ i ∈ K 2, ∑ j ∈ K 2, p i j) < _
    rw [show (∑ i ∈ K 2, ∑ j ∈ K 2, p i j) = 2*(G.induce (W (K 2))).edgeSet.ncard
      from hEdges (K 2), hK2]
    simpa only [← Nat.mul_assoc, show 500*2 = 1000 by decide] using hR
  · change 2*(∑ i ∈ (K 0)ᶜ, ∑ j ∈ (K 0)ᶜ, p i j) < _
    rw [show (∑ i ∈ (K 0)ᶜ, ∑ j ∈ (K 0)ᶜ, p i j) =
      2*(G.induce (W (K 0)ᶜ)).edgeSet.ncard from hEdges (K 0)ᶜ, hKc, hK0]
    simp only [← Nat.mul_assoc, show 2*2 = 4 by decide]
    exact (hComp u).1
  · change 2*(∑ i ∈ (K 1)ᶜ, ∑ j ∈ (K 1)ᶜ, p i j) < _
    rw [show (∑ i ∈ (K 1)ᶜ, ∑ j ∈ (K 1)ᶜ, p i j) =
      2*(G.induce (W (K 1)ᶜ)).edgeSet.ncard from hEdges (K 1)ᶜ, hKc, hK1]
    simp only [← Nat.mul_assoc, show 2*2 = 4 by decide]
    exact (hComp v).1
  · intro s
    change (∑ i, (2*s i*T i-(s i)^2*A i)) ≤ ((∑ x, d x^2 : ℕ) : ℚ)
    rw [Nat.cast_sum]
    simpa only [Nat.cast_pow] using hSecond s
  · intro i j
    have hh := hBound i j
    dsimp only at hh ⊢
    change A i*A j*(n/2+1)+n*(#(S i∩S j)+p j i)+A j*T i+A i*T j ≤
      n*(A i*A j)+(#(S i∩S j)+p j i)*(n/2+1)+(∑ x ∈ S i∩S j,d x)+
      min (U i*p j i) (A j*T i-L*(A i*A j-p j i))+
      min (U j*p i j) (A i*T j-L*(A j*A i-p i j))+
      (∑ l,min (A l*(A i*A j-p j i)) (min (A j*p i l) (A i*p j l))) at hh
    rw [hICard, hISum] at hh
    exact hh
  · intro i j hij
    change a (F j)*n^2 < 50*(n/2-a (F i))*((∑ l ∈ F j, ∑ k ∈ F i, (p k l+p l k))/2)
    rw [hColorMass, hColorMass]
    exact hLower i j hij

end

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
