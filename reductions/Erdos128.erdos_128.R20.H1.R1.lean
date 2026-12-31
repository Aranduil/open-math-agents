import OMAReductions.R_Erdos128_erdos_128_R20
import Mathlib
/-!
# Normalize the R20 physical price and isolate its local dual inequality

H1 is the normalized five-mass existence of nonnegative local dual prices.
H2 is an elementary pointwise dual bound for the crossed and diagonal
triangle-free edge/missing-contact constraints, independent of graph or
normalization. H2 has an ordinary short Lean proof. Homogeneity, zero-mass
handling, exact summation and the price monotonicity in common core size
are verified by main. The 997-leaf numerical normalized witness is further
split into independent symmetry chambers. No external solver or unmerged
proof is used. This is R20.H1, not unrestricted Erdős #128. Credit @damred
R19 n/9, @mattdax R6.H1, @bigdegenenergy #260573, @ashnewmanjones and
Norin--Yepremyan qualitative stability.
-/
namespace OMA.R_Erdos128_erdos_128_R20_H1_R1
open Finset

def H1 : Prop := ∀a:Fin 5→ℚ,(∀i,0≤ a i)→(∑i,a i)=1→
 ∃ (u v w y z : Fin 5 → ℚ),
 (∀i, 0≤ u i ∧ 0≤ v i ∧ 0≤ w i ∧ 0≤ y i ∧ 0≤ z i) ∧
 (∑i : Fin 5,
   let A := a (i+4); let B := a (i+1)
   let K := 5/4+1/2-a i/2-a (i+4)-a (i+2)
   let L := 5/4+1/2-a i/2-a (i+1)-a (i+3)
   z i*(A+B)^2/4+max 0 (3-u i-y i-z i)*(A*B)
   +max 0 (9/4-v i-y i-z i)*(A^2/4)+max 0 (9/4-w i-y i-z i)*(B^2/4)
   +max 0 (B*u i+A*v i+(A+B)*y i-K)*A
   +max 0 (A*u i+B*w i+(A+B)*y i-L)*B)
 ≤ ∑i : Fin 5, (a (i+4)+a (i+1)-2/5)^2
def H2 : Prop := ∀ (a b x e f m n k l : ℚ), 0≤ a → 0≤ b → 0≤ x → 0≤ e → 0≤ f → 0≤ m → 0≤ n →
 x≤ a*b → e≤ a^2/4 → f≤ b^2/4 → m≤ a → n≤ b →
 x≤ b*m+a*n → e≤ a*m → f≤ b*n → x+e+f≤(a+b)*(m+n) → x+e+f≤(a+b)^2/4 →
 ∀ (u v w y z : ℚ), 0≤ u → 0≤ v → 0≤ w → 0≤ y → 0≤ z →
 3*x+9*e/4+9*f/4-k*m-l*n≤ z*(a+b)^2/4+max 0 (3-u-y-z)*(a*b)
 +max 0 (9/4-v-y-z)*(a^2/4)+max 0 (9/4-w-y-z)*(b^2/4)
 +max 0 (b*u+a*v+(a+b)*y-k)*a+max 0 (a*u+b*w+(a+b)*y-l)*b
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R20.H1 :=by
 intro dual priceBound a r s sp rn tot nn small x e f m n bounds
 let fee (a b k l u v w y z:ℚ):ℚ:=z*(a+b)^2/4+max 0 (3-u-y-z)*(a*b)+max 0 (9/4-v-y-z)*(a^2/4)+max 0 (9/4-w-y-z)*(b^2/4)+max 0 (b*u+a*v+(a+b)*y-k)*a+max 0 (a*u+b*w+(a+b)*y-l)*b
 let localFee (a:Fin 5→ℚ)(s:ℚ)(u v w y z:Fin 5→ℚ)(c:Fin 5):ℚ:=fee (a (c+4)) (a (c+1)) (s+1/2-a c/2-a (c+4)-a (c+2)) (s+1/2-a c/2-a (c+1)-a (c+3)) (u c) (v c) (w c) (y c) (z c)
 have scalePos (x r:ℚ)(rn:0≤ r):max 0 (r*x)=r*max 0 x:=by
  by_cases q:0≤ x
  · rw[max_eq_right q,max_eq_right (mul_nonneg rn q)]
  · rw[max_eq_left (le_of_not_ge q),max_eq_left (mul_nonpos_of_nonneg_of_nonpos rn (le_of_not_ge q))];ring
 have homFee(r a b k l u v w y z:ℚ)(rn:0≤ r):fee (r*a) (r*b) (r*k) (r*l) u v w y z=r^2*fee a b k l u v w y z:=by
  simp only[fee]
  have e1:r*b*u+r*a*v+(r*a+r*b)*y-r*k=r*(b*u+a*v+(a+b)*y-k):=by ring
  have e2:r*a*u+r*b*w+(r*a+r*b)*y-r*l=r*(a*u+b*w+(a+b)*y-l):=by ring
  rw[e1,e2,scalePos _ r rn,scalePos _ r rn];ring
 by_cases zr:r=0
 · have az(i:Fin 5):a i=0:=by
    have bound:a i≤∑j,a j:=single_le_sum (fun j _=> nn j) (mem_univ i)
    rw[tot,zr]at bound;exact le_antisymm bound (nn i)
   have vars(i:Fin 5):x i=0∧e i=0∧f i=0∧m i=0∧n i=0:=by
    have b:=bounds i;dsimp at b;simp only[az,zero_mul,zero_add]at b
    rcases b with ⟨xn,en,fn,mn,nn,xb,eb,fb,mb,nb,_⟩
    norm_num at eb fb
    exact ⟨le_antisymm xb xn,le_antisymm eb en,le_antisymm fb fn,le_antisymm mb mn,le_antisymm nb nn⟩
   simp [zr,az,fun i=>(vars i).1,fun i=>(vars i).2.1,fun i=>(vars i).2.2.1,fun i=>(vars i).2.2.2.1,fun i=>(vars i).2.2.2.2]
 · have rp:0< r:=lt_of_le_of_ne rn (Ne.symm zr)
   let b:Fin 5→ℚ:=fun i=> a i/r
   have bn(i:Fin 5):0≤ b i:=div_nonneg (nn i) rn
   have bt:∑i,b i=1:=by unfold b;simp only[div_eq_mul_inv,←sum_mul,tot,mul_inv_cancel₀ zr]
   have ab(i:Fin 5):r*b i=a i:=by unfold b;field_simp
   obtain ⟨u,v,w,y,z,un,p⟩:=dual b bn bt
   change (∑i,localFee b (5/4) u v w y z i)≤∑i,(b (i+4)+b (i+1)-2/5)^2 at p
   let K(i:Fin 5):ℚ:=5/4+1/2-b i/2-b (i+4)-b (i+2)
   let H(i:Fin 5):ℚ:=5/4+1/2-b i/2-b (i+1)-b (i+3)
   have kl(i:Fin 5):r*K i≤ s+r/2-a i/2-a (i+4)-a (i+2):=by
    unfold K;have t1:=ab i;have t2:=ab (i+4);have t3:=ab (i+2);linarith only[t1,t2,t3,small]
   have kr(i:Fin 5):r*H i≤ s+r/2-a i/2-a (i+1)-a (i+3):=by
    unfold H;have t1:=ab i;have t2:=ab (i+1);have t3:=ab (i+3);linarith only[t1,t2,t3,small]
   have price(i:Fin 5):3*x i+9*e i/4+9*f i/4-(s+r/2-a i/2-a (i+4)-a (i+2))*m i-(s+r/2-a i/2-a (i+1)-a (i+3))*n i≤ r^2*localFee b (5/4) u v w y z i:=by
    have q:=bounds i;dsimp at q
    rcases q with ⟨xn,en,fn,mn,nnn,xc,ec,fc,mc,nc,cx,ce,cf,cd,cm⟩
    rcases un i with ⟨un,vn,wn,yn,zn⟩
    have hp:=priceBound (a (i+4)) (a (i+1)) (x i) (e i) (f i) (m i) (n i) (r*K i) (r*H i) (nn _) (nn _) xn en fn mn nnn xc ec fc mc nc cx ce cf cd cm (u i) (v i) (w i) (y i) (z i) un vn wn yn zn
    have hp':3*x i+9*e i/4+9*f i/4-r*K i*m i-r*H i*n i≤ fee (a (i+4)) (a (i+1)) (r*K i) (r*H i) (u i) (v i) (w i) (y i) (z i):=hp
    have hz:=homFee r (b (i+4)) (b (i+1)) (K i) (H i) (u i) (v i) (w i) (y i) (z i) rn
    rw[ab,ab]at hz;rw[hz]at hp'
    have a1:=mul_le_mul_of_nonneg_right (kl i) mn;have a2:=mul_le_mul_of_nonneg_right (kr i) nnn
    change _≤ r^2*fee (b (i+4)) (b (i+1)) (K i) (H i) (u i) (v i) (w i) (y i) (z i)
    linarith only[hp',a1,a2]
   have a1:=sum_le_sum (fun i (_:i∈(univ:Finset (Fin 5)))=> price i)
   rw[←mul_sum]at a1
   have a2:=mul_le_mul_of_nonneg_left p (sq_nonneg r)
   have eq:r^2*(∑i,(b (i+4)+b (i+1)-2/5)^2)=∑i,(a (i+4)+a (i+1)-2*r/5)^2:=by
    rw[mul_sum];apply sum_congr rfl;intro i _
    have t:(r*b (i+4)+r*b (i+1)-2*r/5)^2=r^2*(b (i+4)+b (i+1)-2/5)^2:=by ring
    rw[ab,ab]at t;rw[t]
   rw[eq]at a2;simpa only[add_comm (a (_ + 4)) (a (_ + 1))] using a1.trans a2
end OMA.R_Erdos128_erdos_128_R20_H1_R1
