import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1
import Mathlib.Data.Int.ModEq

-- Credit: @KoukiHama
/-!
Separate the odd local problem for the first two masks into four tasks.
H1 transfers a common order-three expansion to the actual unit parts.
H2 asks only about points on the curve modulo p, with no exact product
identity or assumption about lcms. It asks for the two squares already
in the leading coefficients, and for a lift modulo R^4 with R divisible
by p. The variable s clears denominators and Z=sY. A usable R is the
absolute value of a primitive factor from restricting the curve to a line
in the support. C/s approximates the ordinate along that factor. The
term (Z-C)*b restores the linear dependence of each form on the ordinate.

The exceptional set consists of the 57 prime divisors of the constant
displayed in H2 and H3. This includes 7. H3 asks for the local proof
at all supported residues at these primes, not just the 337 distinguished
triples above 7. H4 handles 3 and 5 with lcm valuations. No prime or
high-order lift is discarded.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  let G := fun s t : ℤ => t*(t^2-s^2)*(t^2-4*s^2)*(t^2-9*s^2)
  let E := fun s t : ℤ => 7*t^6-70*s^2*t^4+147*s^4*t^2-36*s^6
  ∀ p R : ℕ, p.Prime → ∀ s Z C T : ℤ, G s Z=T →
  ∀ (L : List ℕ) (I : ℕ → ℕ) (U : ℕ → ℤ),
  (
    0<R ∧ p∣R ∧ ¬ (p:ℤ)∣s ∧ (p:ℤ)∣Z-C ∧ ¬ (p:ℤ)∣E s C ∧
    (R:ℤ)^4 ∣ G s C-T ∧
    (∀ i<48, I i<4 ∧ ¬ (p:ℤ)∣U i ∧
      ∃ A b : ℤ, s*(L.getD i 1:ℤ)=(R:ℤ)^(I i)*A+(Z-C)*b ∧ A ≡ s*U i [ZMOD (p:ℤ)])) →
  ∃ (r : ℕ) (w : ℤ), 0<r ∧ w.gcd p=1 ∧
    ∀ i<48, ∃ a : ℕ, L.getD i 1=p^(r*I i)*a ∧ ¬p∣a ∧
      (a:ℤ)%p=(w^(I i)*U i)%p

def H2 : Prop :=
  let G := fun s t : ℤ => t*(t^2-s^2)*(t^2-4*s^2)*(t^2-9*s^2)
  let E := fun s t : ℤ => 7*t^6-70*s^2*t^4+147*s^4*t^2-36*s^6
  let data : List (ℕ×ℕ×ℕ×ℕ×ℕ) := [
    (0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,
     0,0x37fda79,0x20404048180810090081018120202041249,0),
    (0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400,
     1,0x13f9279,0x40000000000020000000002004,0)]
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, n+7≤ m → m≤2*n →
  ∀ p : ℕ, p.Prime → 7<p → F (m+4) ≡ 4*F (n+4) [MOD p] →
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  (∃ i<48, p ∣ L.getD i 1) →
  ¬p∣20137230929495284010839498140130725451102990588490540004533982637963018956860911386745355011093484850201304935549518769960698455171693566717258982798496275164486339862556636090744657 →
  ∃ (R : ℕ) (s C : ℤ) (I : ℕ → ℕ) (U : ℕ → ℤ),
    let Z := s*(Y:ℤ)
    let T := s^7*(4*(F X:ℤ))
    0<R ∧ p∣R ∧ ¬ (p:ℤ)∣s ∧ (p:ℤ)∣Z-C ∧ ¬ (p:ℤ)∣E s C ∧
    (R:ℤ)^4 ∣ G s C-T ∧
    (∀ i<48, I i<4 ∧ ¬ (p:ℤ)∣U i ∧
      ∃ A b : ℤ, s*(L.getD i 1:ℤ)=(R:ℤ)^(I i)*A+(Z-C)*b ∧ A ≡ s*U i [ZMOD (p:ℤ)]) ∧
    ∀ t ∈ data, ∃ z : ℤ, z.gcd p=1 ∧
    (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      z^2%p

def H3 : Prop :=
  let data : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,
     0,0x37fda79,0x20404048180810090081018120202041249,0),
    (0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400,
     1,0x13f9279,0x40000000000020000000002004,0)]
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, n+7 ≤ m → F (m+4) = 4*F (n+4) →
  ∀ p : ℕ, Nat.Prime p → 5<p →
  p∣20137230929495284010839498140130725451102990588490540004533982637963018956860911386745355011093484850201304935549518769960698455171693566717258982798496275164486339862556636090744657 →
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  (∃ i<48, p ∣ L.getD i 1) →
  ∃ (r : ℕ) (I : ℕ → ℕ) (U : ℕ → ℤ) (w : ℤ), 0 < r ∧ (p≤5 → r=1) ∧ w.gcd p=1 ∧
    (∀ i<48, ∃ a : ℕ, L.getD i 1=p^(r*I i)*a ∧ ¬p∣a ∧
      (a:ℤ)%p=(w^(I i)*U i)%p) ∧
    ∀ t ∈ data, ∃ z : ℤ, z.gcd p=1 ∧
    (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      (z^2 * 2^(if p=3 then t.2.2.1/2^((X%9*12+Y%9)%27)%2 else if p=5 then
        t.2.2.2.1/2^((X%25*50+Y%25)%140)%2 else 0))%p

def H4 : Prop :=
  let data : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,
     0,0x37fda79,0x20404048180810090081018120202041249,0),
    (0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400,
     1,0x13f9279,0x40000000000020000000002004,0)]
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, n+7 ≤ m → F (m+4) = 4*F (n+4) →
  ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p≤5 →
    (lcmInterval n 7).factorization p = (lcmInterval m 7).factorization p →
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  (∃ i<48, p ∣ L.getD i 1) →
  ∃ (r : ℕ) (I : ℕ → ℕ) (U : ℕ → ℤ) (w : ℤ), 0 < r ∧ (p≤5 → r=1) ∧ w.gcd p=1 ∧
    (∀ i<48, ∃ a : ℕ, L.getD i 1=p^(r*I i)*a ∧ ¬p∣a ∧
      (a:ℤ)%p=(w^(I i)*U i)%p) ∧
    ∀ t ∈ data, ∃ z : ℤ, z.gcd p=1 ∧
    (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      (z^2 * 2^(if p=3 then t.2.2.1/2^((X%9*12+Y%9)%27)%2 else if p=5 then
        t.2.2.2.1/2^((X%25*50+Y%25)%140)%2 else 0))%p

theorem limit {n m : ℕ}
    (eq : (m+4)*((m+4)^2-1)*((m+4)^2-4)*((m+4)^2-9) =
      4*((n+4)*((n+4)^2-1)*((n+4)^2-4)*((n+4)^2-9))) : m ≤ 2*n := by
  by_contra bad
  have k : 2*n+5 ≤ m+4 := by omega
  have sq := Nat.pow_le_pow_left k 2
  have le := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul k (Nat.sub_le_sub_right sq 1))
    (Nat.sub_le_sub_right sq 4)) (Nat.sub_le_sub_right sq 9)
  rw [eq] at le
  have u : (2*n+5)^2 = 4*n^2+20*n+25 := by ring
  have w : (n+4)^2 = n^2+8*n+16 := by ring
  have s1 : (2*n+5)^2-1=4*n^2+20*n+24 := by omega
  have s4 : (2*n+5)^2-4=4*n^2+20*n+21 := by omega
  have s9 : (2*n+5)^2-9=4*n^2+20*n+16 := by omega
  have t1 : (n+4)^2-1=n^2+8*n+15 := by omega
  have t4 : (n+4)^2-4=n^2+8*n+12 := by omega
  have t9 : (n+4)^2-9=n^2+8*n+7 := by omega
  rw [s1,s4,s9,t1,t4,t9] at le
  ring_nf at le
  omega

theorem scaleEq (s : ℤ) (m : ℕ) :
    let Y := m+4
    let Z := s*(Y:ℤ)
    Z*(Z^2-s^2)*(Z^2-4*s^2)*(Z^2-9*s^2) =
      s^7*((Y*(Y^2-1)*(Y^2-4)*(Y^2-9) : ℕ):ℤ) := by
  dsimp only
  have t : 16 ≤ (m+4)^2 := Nat.pow_le_pow_left (Nat.le_add_left 4 m) 2
  push_cast [Nat.cast_sub (show 1≤(m+4)^2 by omega),Nat.cast_sub (show 4≤(m+4)^2 by omega),
    Nat.cast_sub (show 9≤(m+4)^2 by omega)]
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1.H2 := by
  intro transfer table bad small
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1.H2
  dsimp only
  intro n m gap eq p pr np localEq sup
  by_cases tiny : p≤5
  · exact small n m gap eq p pr np tiny (localEq tiny) sup
  by_cases exc : p∣20137230929495284010839498140130725451102990588490540004533982637963018956860911386745355011093484850201304935549518769960698455171693566717258982798496275164486339862556636090744657
  · exact bad n m gap eq p pr (by omega) exc sup
  have hp : 7<p := by
    have no : p≠7 := fun e => exc (e.symm ▸ (by decide : 7 ∣ 20137230929495284010839498140130725451102990588490540004533982637963018956860911386745355011093484850201304935549518769960698455171693566717258982798496275164486339862556636090744657))
    have v : p≠6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ pr)
    omega
  have hi := limit eq
  have ord := table n m gap hi p pr hp (congrArg (fun t : ℕ => t%p) eq) sup exc
  obtain ⟨R,s,C,I,U,a,b,c,d,e,f,g,j⟩ := ord
  have te := scaleEq s m
  dsimp only at te
  rw [eq,Nat.cast_mul,Nat.cast_ofNat] at te
  obtain ⟨r,w,pos,gw,units⟩ := transfer p R pr s (s*((m+4:ℕ):ℤ)) C _ te _ I U
    ⟨a,b,c,d,e,f,g⟩
  refine ⟨r,I,U,w,pos,fun h => by omega,gw,units,?_⟩
  intro t ht
  obtain ⟨z,hz,r⟩ := j t ht
  refine ⟨z,hz,?_⟩
  simpa only [if_neg (by omega : p≠3),if_neg (by omega : p≠5),pow_zero,mul_one] using r

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1
