import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Eliminate the auxiliary degree-square sum and minimum degree. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 (∀ (n a t s P Q W d bound : ℕ),
   let c := min bound s
   let z x := (P + a*x - (Q + 3*n*x + t*(s-x)))/2
   a ≤ 3*n → 4*n+2 ≤ a+t → d ≤ bound → 0 < z d →
   z d ≤ z c ∧ (3*n*d+W < P+6*z d → 3*n*c+W < P+6*z c)) ∧
 (∀ (n M l m : ℕ), l ≤ m → m ≤ M → 2*m ≤ n → m ≤ n-1 → 4*M+2 ≤ 3*n →
   4*m*(M-m)+(n-1-m)*(n-2*m) ≤ 4*l*(M-l)+(n-1-l)*(n-2*l))

def H2 : Prop :=
 ∀(n e u v:ℕ)(A:Fin 3×Fin 3 → ℕ)(p:Fin 3×Fin 3 → Fin 3×Fin 3 → ℕ),
 let I:=Fin 3×Fin 3;let a R:=∑i∈R,A i;let F j:=univ.filter fun i:I=>i.1=j;let K j:=univ.filter fun i:I=>i.2=j
 let C j:=a (F j);let B:=n^2;let k:=n/2;let L:=23*n/200+1;let M:=u+v
 let U (i:I):=if i.2=0 then v else if i.2=1 then u else min ((2*n-1)/5) (M-L)
 let w T R:=∑j∈R,∑i∈T,(p i j+p j i);let q i j:=w (F i) (F j)/2;let T i:=∑j,p j i
 let D:=(14163*n*e-931*n^3-1)/11240;let C':=min D (M*e)
 let Z:=(2*B*e+(4*M+2)*C'-(8*e^2+3*n*C'+2*(n+1)*e+4*k*(M*e-C')))/2
 12≤n → (n%2=0∨21≤n) → B<8*e → 25*e<4*B → 3*B*(n+3*C 0)<100*(3*k-n)*e →
 C 2≤C 1 → C 1≤C 0 → n<5*C 2 → 3*n<10*C 1 → 5*C 0<2*n →
 a univ=n → a (K 0)=u → a (K 1)=v → 0<A (0,1) → 0<A (2,0) →
 n≤2*M → 500*M<361*n → 1000*L<313*n →
 (∀z∈({u,v,L}:Finset ℕ),4*e<4*z*(M-z)+(n-1-z)*(n-2*z)) →
 n*e≤2*D → 10*n*e<6*D+n^3 → 3*n*C'+8*e^2<2*B*e+6*Z →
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

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n e D u v m A p
  dsimp only
  intro hn ho hlo hhi hdens h21 h10 hsmall hmid hbig hmass hu hv ha hb hhalf hM
    hLm hm hE hd1 hd2 hd3 hd4 hsum hdeg hp hK hind hK0 hK1 hsq hcubic
    hpair htri hcut hq hqcut
  classical
  let I := Fin 3 × Fin 3
  let L := 23*n/200+1
  let k := n/2
  let M := u+v
  let T (i : I) := ∑ j, p j i
  let bound := (14163*n*e-931*n^3-1)/11240
  let c := min bound (M*e)
  let z (d : ℕ) := (2*n^2*e+(4*M+2)*d-(8*e^2+3*n*d+2*(n+1)*e+4*k*(M*e-d)))/2
  have ha' : 4*M+2 ≤ 3*n := by
    change 500*M < 361*n at hM
    clear * - hn hM
    by_cases h : 18 ≤ n
    · omega
    · interval_cases n <;> omega
  have hat : 4*n+2 ≤ (4*M+2)+4*k := by
    change n ≤ 2*M at hhalf
    dsimp [k]
    clear * - hhalf
    omega
  have hb' : D ≤ bound := by
    dsimp only [bound]
    clear * - hd4
    omega
  have hZ : 0 < z D := by
    specialize hcubic (fun _ => (L : ℚ)) (fun _ => 0) (by intro i; positivity)
    have hL : (0 : ℚ) < L := by positivity
    have hterm (i : I) :
        (L : ℚ)^3*A i ≤ 3*(L : ℚ)^2*T i-2*(L : ℚ)^3*A i := by
      have hi : L*A i ≤ T i := (hdeg i).1
      have hi' : (L : ℚ)*A i ≤ T i := by exact_mod_cast hi
      have ht := mul_le_mul_of_nonneg_left hi' (show (0 : ℚ) ≤ 3*(L : ℚ)^2 by positivity)
      linarith only [ht]
    have hpositive : 0 < ∑ i : I, (L : ℚ)^3*A i := by
      rw [← mul_sum]
      have hN : (∑ i : I, (A i : ℚ)) = n := by exact_mod_cast hmass
      rw [hN]
      positivity
    have hs := sum_le_sum (s := (univ : Finset I)) fun i _ => hterm i
    simp only [mul_zero, zero_mul, add_zero] at hcubic
    exact_mod_cast (lt_of_lt_of_le (hpositive.trans_le hs) hcubic)
  -- The cubic budget and its slack are largest at the capped degree-square sum.
  have hmono :
      z D ≤ z c ∧ (3*n*D+8*e^2 < 2*n^2*e+6*z D → 3*n*c+8*e^2 < 2*n^2*e+6*z c) := by
    have hQ (x : ℕ) : (8*e^2+2*(n+1)*e)+3*n*x = 8*e^2+3*n*x+2*(n+1)*e := by
      exact Nat.add_right_comm _ _ _
    have hzD : 0 < (2*n^2*e+(4*M+2)*D-((8*e^2+2*(n+1)*e)+3*n*D+
        4*k*(M*e-D)))/2 := by
      rw [hQ D]
      exact hZ
    have hbnd := h1.1 n (4*M+2) (4*k) (M*e) (2*n^2*e) (8*e^2+2*(n+1)*e)
      (8*e^2) D bound ha' hat hb' hzD
    dsimp only at hbnd
    simpa only [hQ] using hbnd
  refine h2 n e u v A p hn ho hlo hhi hdens h21 h10 hsmall hmid hbig hmass hu hv ha hb hhalf hM
    ?_ ?_ ?_ ?_ (hmono.2 hd3) hsum hdeg hp
    hK hind hK0 hK1 ?_ ?_ hpair htri hcut hq hqcut
  · clear * - hLm hm
    omega
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with heq | heq | heq
    · subst x
      exact hE u (by simp)
    · subst x
      exact hE v (by simp)
    · subst x
      have hmM : m ≤ M := by
        change n ≤ 2*M at hhalf
        clear * - hhalf hm
        omega
      have hm2 : 2*m ≤ n := by
        clear * - hm
        omega
      have hmn : m ≤ n-1 := by
        clear * - hm hn
        omega
      have h := h1.2 n M L m hLm hmM hm2 hmn ha'
      exact (hE m (by simp)).trans_le h
  · have h := Nat.mul_le_mul_left 2 hb'
    exact hd1.trans h
  · exact hd2.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hb') _)
  · intro s
    exact (hsq s).trans (by exact_mod_cast hb')
  · intro b r hb
    exact (hcubic b r hb).trans (by exact_mod_cast hmono.1)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
