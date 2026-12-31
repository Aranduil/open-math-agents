import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1

-- Credit: @KoukiHama
/-!
Dyadic computation for all four reciprocity products in the ratio four case.

* The equality of 2-adic orders of the two interval lcms gives X = 0 mod 8
  and Y odd. No bound on either input is used.
* If X is nonzero mod 128, a Taylor expansion reduces the curve equation
  mod 32768 to a test on the two centers mod 2048. On four branches an
  inverse table recovers the second center. For X = 0 mod 128 the expansion
  at 0 and one of the four odd roots controls the scaled centers mod 32.
* A zero in a raw table means that the 2-adic order and odd part are not
  fully known. The only simultaneous holes need the unit relation at
  (-8/5,13/5) and its negative. Remaining choices are enumerated.
* Bit columns evaluate 180 complete local profiles in parallel. The
  inverse table, the case split, all completions, the transpose and the
  mask checks are verified in the kernel. No external oracle is used.
-/

/- At two, equality of just the two valuations of the lcms suffices
to put the two centers on the desired branches.
The interval argument starts from the lcm recurrence in
lefttosolve2/open-math-agents, Erdos677.erdos_677.R3, lines 31-38. -/
namespace SignTwo
open Finset
def F (x : ℕ) := x*(x^2-1)*(x^2-4)*(x^2-9)
private theorem interval_succ (n k : ℕ) :
    lcmInterval n (k + 1) = Nat.lcm (n + k + 1) (lcmInterval n k) := by
  have h : Ioc n (n + (k + 1)) = insert (n + k + 1) (Ioc n (n + k)) := by
    ext i
    simp only [mem_Ioc, mem_insert]
    omega
  simp only [lcmInterval, h, lcm_insert, id_eq]
  rfl

private theorem gd {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Nat.gcd x (Nat.lcm y z) = Nat.lcm (Nat.gcd x y) (Nat.gcd x z) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mul_dvd_mul_right (Nat.lcm_pos hx (Nat.lcm_pos hy hz))
    rw [Nat.gcd_mul_lcm, ← Nat.lcm_mul_left]
    apply Nat.lcm_dvd
    · rw [← Nat.gcd_mul_lcm x y]
      exact Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _)
        (Nat.lcm_dvd_lcm_of_dvd_right x (Nat.dvd_lcm_left _ _))
    · rw [← Nat.gcd_mul_lcm x z]
      exact Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _)
        (Nat.lcm_dvd_lcm_of_dvd_right x (Nat.dvd_lcm_right _ _))
  · exact Nat.lcm_dvd (Nat.gcd_dvd_gcd_of_dvd_right x (Nat.dvd_lcm_left _ _))
      (Nat.gcd_dvd_gcd_of_dvd_right x (Nat.dvd_lcm_right _ _))

def interval (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => Nat.lcm z (u+i+1)) j
def prod7 (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => z*(u+i+1)) j
def excess (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => z * Nat.gcd (u+i+1) (interval 0 i)) j

private theorem interval_step (r j : Nat) : interval r (j+1) = Nat.lcm (interval r j) (r+j+1) := rfl
private theorem prod_step (r j : Nat) : prod7 r (j+1) = prod7 r j * (r+j+1) := rfl
private theorem excess_step (r j : Nat) : excess r (j+1) = excess r j * Nat.gcd (r+j+1) (interval 0 j) := rfl
private theorem align (r j : Nat) : lcmInterval r j = interval r j := by
  induction j with
  | zero => change lcmInterval r 0 = 1; simp [lcmInterval]
  | succ j ih => rw [interval_succ, ih, interval_step, Nat.lcm_comm]
private theorem posI (n k : Nat) : 0 < interval n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

private theorem mirror (n t k : Nat) :
    Nat.gcd (n+t+k+1) (interval n k) = Nat.gcd (n+t+k+1) (interval t k) := by
  have head (u j : Nat) : interval u (j+1) = Nat.lcm (interval (u+1) j) (u+1) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [interval_step u (j+1), ih, interval_step (u+1) j, show u+(j+1)+1 = u+1+j+1 by omega,
        Nat.lcm_assoc, Nat.lcm_comm (u+1), ← Nat.lcm_assoc]
  induction k generalizing n t with
  | zero => rfl
  | succ k ih =>
    rw [interval_step, head t k, gd (by omega) (posI _ _) (by omega),
      gd (by omega) (posI _ _) (by omega)]
    have h := ih n (t+1)
    rw [show n+(t+1)+k+1 = n+t+(k+1)+1 by omega] at h
    rw [h, ← Nat.gcd_self_sub_right (m:=n+t+(k+1)+1) (n:=n+k+1) (by omega),
      show n+t+(k+1)+1-(n+k+1) = t+1 by omega]

private theorem product_excess (n k : Nat) : prod7 n k = excess n k * interval n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : Nat.gcd (n+k+1) (interval n k) = Nat.gcd (n+k+1) (interval 0 k) := mirror n 0 k
    rw [prod_step, ih, excess_step, interval_step, ← h,
      Nat.lcm_comm (interval n k), Nat.mul_assoc (excess n k) (Nat.gcd _ _),
      Nat.gcd_mul_lcm]
    ac_rfl

private theorem per60 (n k : Nat) (hk : k ≤ 7) : excess n k = excess (n%60) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd : ∀ j : Fin 7, interval 0 j.val ∣ 60 := by decide
    have h : interval 0 k ∣ 60 := hd ⟨k,by omega⟩
    have e : Nat.gcd (n+k+1) (interval 0 k) = Nat.gcd (n%60+k+1) (interval 0 k) := by
      rw [Nat.gcd_comm, Nat.gcd_comm (n%60+k+1), Nat.gcd_rec (interval 0 k) (n+k+1),
        Nat.gcd_rec (interval 0 k) (n%60+k+1), Nat.add_assoc n, Nat.add_assoc (n%60),
        Nat.add_mod n, Nat.add_mod (n%60), Nat.mod_mod_of_dvd n h]
    rw [excess_step,excess_step, ih (by omega),e]

private theorem prod_eq (n : Nat) : ((fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9)) (n+4)) = prod7 n 7 := by
  have h1 : (n+4)^2-1 = (n+3)*(n+5) := by
    have : (n+4)^2 = (n+3)*(n+5)+1 := by grind
    omega
  have h2 : (n+4)^2-4 = (n+2)*(n+6) := by
    have : (n+4)^2 = (n+2)*(n+6)+4 := by grind
    omega
  have h3 : (n+4)^2-9 = (n+1)*(n+7) := by
    have : (n+4)^2 = (n+1)*(n+7)+9 := by grind
    omega
  dsimp only
  rw [h1,h2,h3]
  change _ = 1*(n+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)*(n+7)
  rw [Nat.one_mul]
  ac_rfl

private theorem local_gcd (p n j : ℕ) (hp : 0 < p) :
    Nat.gcd p (interval n j) = Nat.gcd p (interval (n%p) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have pair : Nat.gcd p (n+j+1) = Nat.gcd p (n%p+j+1) := by
      rw [Nat.gcd_rec p (n+j+1),Nat.gcd_rec p (n%p+j+1),
        Nat.add_assoc n,Nat.add_assoc (n%p),Nat.mod_add_mod]
    rw [interval_step,interval_step,gd hp (posI _ _) (by omega),
      gd hp (posI _ _) (by omega), ih, pair]

def order (n : ℕ) := n.factorization 2
def side (n : ℕ) : ℕ := if n%2=1 then 4 else if n%4=2 then 3 else 2

theorem excess_order (n : ℕ) : 0 < excess n 7 ∧ order (excess n 7)=side n := by
  have tab : ∀ j : Fin 60, 0 < excess j.val 7 ∧
      2^(side j.val) ∣ excess j.val 7 ∧ ¬ 2^(side j.val+1) ∣ excess j.val 7 := by
    decide +kernel
  obtain ⟨pos,lo,hi⟩ := tab ⟨n%60,by omega⟩
  rw [per60 n 7 le_rfl]
  have a := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp lo
  have b := mt (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr hi
  have u : side (n%60)=side n := by simp only [side];split_ifs <;> omega
  refine ⟨pos,?_⟩
  rw [←u,order]
  change side (n%60) ≤ (excess (n%60) 7).factorization 2 at a
  change ¬side (n%60)+1 ≤ (excess (n%60) 7).factorization 2 at b
  omega

theorem cap8 (n : ℕ) : 3 ≤ order (lcmInterval n 7) ↔ n%8≠0 := by
  rw [align,order,←Nat.prime_two.pow_dvd_iff_le_factorization (posI n 7).ne']
  change 8 ∣ interval n 7 ↔ _
  rw [←Nat.gcd_eq_left_iff_dvd, local_gcd 8 n 7 (by decide)]
  exact (by decide +kernel : ∀ j : Fin 8, Nat.gcd 8 (interval j.val 7)=8 ↔ j.val ≠ 0)
    ⟨n%8,by omega⟩

theorem times {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    order (x*y)=order x+order y := by
  unfold order;rw [Nat.factorization_mul hx.ne' hy.ne'];rfl

theorem readF (n : ℕ) : 0<F (n+4) ∧ order (F (n+4))=side n+order (lcmInterval n 7) := by
  have e : F (n+4)=prod7 n 7 := prod_eq n
  obtain ⟨t,d⟩ := excess_order n
  rw [e,product_excess,align,times t (posI n 7),d]
  exact ⟨Nat.mul_pos t (posI n 7),rfl⟩

theorem branches {n m : ℕ} (e : F (m+4)=4*F (n+4))
    (M : order (lcmInterval n 7)=order (lcmInterval m 7)) :
    (n+4)%8=0 ∧ (m+4)%2=1 := by
  have four : order 4=2 := Nat.factorization_pow_self Nat.prime_two (n:=2)
  have t := (readF m).2
  rw [e,times (by decide) (readF n).1,four,(readF n).2,M] at t
  have u : n%4=0 ∧ m%2=1 := by
    unfold side at t
    split_ifs at t <;> omega
  have w := (cap8 n).mp (M.symm ▸ (cap8 m).mpr (by omega))
  omega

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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem lines {X Y : ℕ} (lo : X+7 ≤ Y) (hi : Y+4 ≤ 2*X) :
    ∀ x ∈ ([2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2] : List ℕ), 0 < x := by
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true]
  repeat' first | apply And.intro | omega

end SignTwo

/- Two affine forms can have arbitrarily large dyadic orders together.
The normal coordinates at (-8/5,13/5) give a relation between their
unit parts, without truncating either order. -/
namespace SignTwo
def f (x : ℤ) := x^7-14*x^5+49*x^3-36*x
def G (x : ℤ) := x^7-350*x^5+30625*x^3-562500*x
def D (x : ℤ) := 7*x^6-1750*x^4+91875*x^2-562500

theorem scaled (x : ℤ) : G (5*x) = 5^7*f x := by unfold f G;ring

theorem expanded (y w : ℤ) : ∃ t : ℤ, G (y+w)=G y+w*(D y+w*t) := by
  refine ⟨21*y^5+35*y^4*w+35*y^3*w^2+21*y^2*w^3+7*y*w^4+w^5
    -350*(10*y^3+10*y^2*w+5*y*w^2+w^3)+30625*(3*y+w),?_⟩
  unfold G D
  ring

theorem linear {A B : ℤ} (ha : 256∣A) (hb : 256∣B)
    (eq : G (13+(4*A-B))=4*G (-8+(A+B))) :
    ∃ P R : ℤ, A*P+2*B*R=0 ∧ P%8=5 ∧ R%8=5 := by
  obtain ⟨U,a⟩ := expanded 13 (4*A-B)
  obtain ⟨V,b⟩ := expanded (-8) (A+B)
  rw [a,b] at eq
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  let s := (4*x-y)*U
  let t := (x+y)*V
  refine ⟨-303555+64*(s-t),40365-8*(s+4*t),?_,by omega,by omega⟩
  apply mul_left_cancel₀ (show (16:ℤ)≠0 by decide)
  rw [mul_zero]
  have i : G 13=4*G (-8) := by decide
  rw [i, show D 13= -1229712 by decide,show D (-8)= -15492 by decide] at eq
  unfold s t
  linear_combination eq

theorem sameOrder {a b : ℕ} {x y : ℤ} (ox : x%2=1) (oy : y%2=1)
    (h : 2^a*x=2^b*y) : a=b ∧ x=y := by
  have le (i j : ℕ) (w z : ℤ) (ow : w%2=1) (e : 2^i*w=2^j*z) : j ≤ i := by
    by_contra bad
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : i+1≤j)
    rw [hk,pow_add,pow_succ,mul_assoc,mul_assoc] at e
    have t := mul_left_cancel₀ (show (2:ℤ)^i ≠ 0 by positivity) e
    omega
  have u := Nat.le_antisymm (le b a y x oy h.symm) (le a b x y ox h)
  subst b
  exact ⟨rfl,mul_left_cancel₀ (by positivity) h⟩

theorem coupled {A B U V : ℤ} {i j : ℕ}
    (ha : 256∣A) (hb : 256∣B)
    (eq : G (13+(4*A-B))=4*G (-8+(A+B)))
    (a : A=2^i*U) (b : B=2^j*V) (ou : U%2=1) (ov : V%2=1) :
    i=j+1 ∧ (U+V)%8=0 := by
  obtain ⟨P,R,h,hp,hr⟩ := linear ha hb eq
  have t : 2^i*(U*P)=2^(j+1)*(-(V*R)) := by
    rw [a,b] at h
    rw [pow_succ]
    linear_combination h
  have e : U*P%2=1 := by rw [Int.mul_emod,ou,show P%2=1 by omega];decide
  have v : -(V*R)%2=1 := by
    have z : V*R%2=1 := by rw [Int.mul_emod,ov,show R%2=1 by omega];decide
    omega
  obtain ⟨a1,a2⟩ := sameOrder e v t
  have r : (U*P+V*R)%8=0 := by rw [a2,neg_add_cancel];rfl
  rw [Int.add_emod,Int.mul_emod U,Int.mul_emod V,hp,hr] at r
  exact ⟨a1,by omega⟩

theorem onCurve {X Y : ℤ} (eq : f Y=4*f X) :
    let A := X+Y-1
    let B := 4*X-Y+9
    G (13+(4*A-B))=4*G (-8+(A+B)) := by
  dsimp only
  rw [show 13+(4*(X+Y-1)-(4*X-Y+9))=5*Y by ring,
    show -8+(X+Y-1+(4*X-Y+9))=5*X by ring,scaled,scaled,eq]
  ring

end SignTwo

namespace SignTwo

def lin (t : ℤ) := 7*t^6-70*t^4+147*t^2-36
def quad (t : ℤ) := 21*t^5-140*t^3+147*t

theorem taylor (x h : ℤ) :
    ∃ U : ℤ, f (x+h)=f x+h*(lin x+h*(quad x+h*U)) := by
  refine ⟨35*x^4+35*x^3*h+21*x^2*h^2+7*x*h^3+h^4-14*(10*x^2+5*x*h+h^2)+49,?_⟩
  unfold f lin quad
  ring

theorem castF (x : ℕ) : (F x:ℤ)=f x := by
  by_cases h : 3≤x
  · have a : 9≤x^2 := Nat.pow_le_pow_left h 2
    unfold F f
    push_cast [Nat.cast_sub (show 9≤x^2 by omega), Nat.cast_sub (show 4≤x^2 by omega),
      Nat.cast_sub (show 1≤x^2 by omega)]
    ring
  · have t : x=0 ∨ x=1 ∨ x=2 := by omega
    rcases t with rfl|rfl|rfl <;> decide

theorem curve {X Y : ℕ} (eq : F Y=4*F X) : f Y=4*f X := by
  rw [←castF,←castF,eq];push_cast;rfl

theorem modExpansion (t : ℕ) (r : ℤ) (dvd : 16∣r*lin t) :
    r*f (t%2048:ℕ)%32768=r*f t%32768 := by
  let w : ℤ := -((t/2048:ℕ):ℤ)
  have e : ((t%2048:ℕ):ℤ)=(t:ℤ)+2048*w := by unfold w;omega
  obtain ⟨u,hu⟩ := taylor t (2048*w)
  obtain ⟨z,hz⟩ := dvd
  rw [e,hu]
  have a : r*(f t+2048*w*(lin t+2048*w*(quad t+2048*w*u)))=
      r*f t+32768*(w*z+128*r*w^2*(quad t+2048*w*u)) := by
    linear_combination 2048*w*hz
  rw [a,Int.add_mul_emod_self_left]

theorem lowCurve {X Y : ℕ} (eq : F Y=4*F X) (x : X%8=0) (y : Y%2=1) :
    F (Y%2048)%32768=4*F (X%2048)%32768 := by
  have dx : 16 ∣ 4*lin X := by
    obtain ⟨a,h⟩ := Nat.dvd_of_mod_eq_zero (show X%2=0 by omega)
    let v := (a:ℤ)
    refine ⟨112*v^6-280*v^4+147*v^2-9,?_⟩
    rw [h];unfold lin v;push_cast;ring
  have dy : 16 ∣ 1*lin Y := by
    obtain ⟨a,h⟩ := Nat.odd_iff.mpr y
    let v := (a:ℤ)
    refine ⟨28*v^6+84*v^5+35*v^4-70*v^3-42*v^2+7*v+3,?_⟩
    rw [h];unfold lin v;push_cast;ring
  have h := modExpansion Y 1 dy
  rw [one_mul,one_mul,curve eq,←modExpansion X 4 dx] at h
  apply Int.ofNat_inj.mp
  push_cast
  rw [castF,castF]
  exact h

theorem negative {X Y : ℤ} (eq : f Y=4*f X) :
    let A := X+Y+1
    let B := 4*X-Y-9
    G (13+(4*(-A)-(-B)))=4*G (-8+((-A)+(-B))) := by
  have e : f (-Y)=4*f (-X) := by
    rw [show f (-Y) = -f Y by unfold f;ring,show f (-X) = -f X by unfold f;ring,eq]
    ring
  have t := onCurve e
  dsimp only at t ⊢
  rw [show -(X+Y+1)= -X + -Y-1 by ring,
    show -(4*X-Y-9)=4*(-X)- -Y+9 by ring]
  exact t

end SignTwo

namespace SignTwo
open Finset

/- Raw nibbles are zero when the local unit cannot be read. Nonzero
nibbles encode the odd residue modulo 8 plus eight times the parity
of the order. The second coordinate chooses the one free index, or
zero if no choice is needed. The third packs the indices into fullTable.
The three 48-entry lists give columns of the same table as bit sets.
Every bit used below is checked against the row data. -/
def rawTable : List (ℕ × ℕ × ℕ) := [
  (0x15991f57b9d7dd331b5357373935f3f773db55b1175d7539,0,0x0),
  (0x15991f57f9d7dd331b5357373935f3f773db55b117597539,0,0x101010101010101),
  (0x15995f5799d3dd731b1357373935f3f773db55b5175b7539,0,0x202020202020202),
  (0x15995f57d9d3dd731b1357373935f3f773db55b5175f7539,0,0x303030303030303),
  (0x15dd3b571dd1d9131f7357373d35f7f7739f55f717557539,0,0x404040404040404),
  (0x15dd3b571dd5d9131f7357373d35f7f7739f55f717557539,0,0x505050505050505),
  (0x15dd3b573dd3d9131f7357373d35f7f7739f55f717577539,0,0x606060606060606),
  (0x15dd3b573dd7d9131f7357373d35f7f7739f55f717577539,0,0x707070707070707),
  (0x15dd3b575dd1d9131f7357373d35f7f7739f55f717517539,0,0x808080808080808),
  (0x15dd3b575dd5d9131f7357373d35f7f7739f55f717517539,0,0x909090909090909),
  (0x15dd3b577dd3d9131f7357373d35f7f7739f55f717537539,0,0xa0a0a0a0a0a0a0a),
  (0x15dd3b577dd7d9131f7357373d35f7f7739f55f717537539,0,0xb0b0b0b0b0b0b0b),
  (0x15dd3b579dd9d9131f7357373d35f7f7739f55f7175d7539,0,0xc0c0c0c0c0c0c0c),
  (0x15dd3b579ddbd9131f7357373d35f7f7739f55f7175d7539,0,0xd0d0d0d0d0d0d0d),
  (0x15dd3b57bddbd9131f7357373d35f7f7739f55f7175f7539,0,0xe0e0e0e0e0e0e0e),
  (0x15dd3b57bdddd9131f7357373d35f7f7739f55f7175f7539,0,0xf0f0f0f0f0f0f0f),
  (0x15dd3b57ddddd9131f7357373d35f7f7739f55f717597539,0,0x1010101010101010),
  (0x15dd3b57dddfd9131f7357373d35f7f7739f55f717597539,0,0x1111111111111111),
  (0x15dd3b57fdd9d9131f7357373d35f7f7739f55f7175b7539,0,0x1212121212121212),
  (0x15dd3b57fddfd9131f7357373d35f7f7739f55f7175b7539,0,0x1313131313131313),
  (0x15dd7b571dd9d9531f3357373d35f7f7739f55f317517539,0,0x1414141414141414),
  (0x15dd7b571dddd9531f3357373d35f7f7739f55f317517539,0,0x1515151515151515),
  (0x15dd7b573dd1d9531f3357373d35f7f7739f55f317537539,0,0x1616161616161616),
  (0x15dd7b573dd3d9531f3357373d35f7f7739f55f317537539,0,0x1717171717171717),
  (0x15dd7b573dd5d9531f3357373d35f7f7739f55f317537539,0,0x1818181818181818),
  (0x15dd7b573dd7d9531f3357373d35f7f7739f55f317537539,0,0x1919191919191919),
  (0x15dd7b575ddbd9531f3357373d35f7f7739f55f317557539,0,0x1a1a1a1a1a1a1a1a),
  (0x15dd7b575ddfd9531f3357373d35f7f7739f55f317557539,0,0x1b1b1b1b1b1b1b1b),
  (0x15dd7b577dd0d9531f3357373d35f7f7739f55f317577539,36,0x232221201f1e1d1c),
  (0x37b1b113b39b93f75595351515351919519f335917337539,0,0x2424242424242424),
  (0x37b1b113b39bd3f75595351515351919519f335917337539,0,0x2525252525252525),
  (0x37b1b313b1fb03f75595351517351919519f335917317539,35,0x2d2c2b2a29282726),
  (0x37b1b513b7dbb3f75595351511351919519f335917377539,0,0x2e2e2e2e2e2e2e2e),
  (0x37b1b513b7dbf3f75595351511351919519f335917377539,0,0x2f2f2f2f2f2f2f2f),
  (0x37b1b713b5bb13f75595351513351919519f335917357539,0,0x3030303030303030),
  (0x37b1b713b5bb33f75595351513351919519f335917357539,0,0x3131313131313131),
  (0x37b1b713b5bb53f75595351513351919519f335917357539,0,0x3232323232323232),
  (0x37b1b713b5bb73f75595351513351919519f335917357539,0,0x3333333333333333),
  (0x37b5b113b3fb37f75195351515351919519f331917377539,0,0x3434343434343434),
  (0x37b5b113b3fb77f75195351515351919519f331917377539,0,0x3535353535353535),
  (0x37b5b313b1db17f75195351517351919519f331917357539,0,0x3636363636363636),
  (0x37b5b313b1db57f75195351517351919519f331917357539,0,0x3737373737373737),
  (0x37b5b513b7bb37f75195351511351919519f331917337539,0,0x3838383838383838),
  (0x37b5b513b7bb77f75195351511351919519f331917337539,0,0x3939393939393939),
  (0x37b5b713b59b17f75195351513351919519f331917317539,0,0x3a3a3a3a3a3a3a3a),
  (0x37b5b713b59b57f75195351513351919519f331917317539,0,0x3b3b3b3b3b3b3b3b),
  (0x37b5b913bb3b97f7519535151d351919519f3319173f7539,0,0x3c3c3c3c3c3c3c3c),
  (0x37b5b913bb7bb7f7519535151d351919519f3319173f7539,0,0x3d3d3d3d3d3d3d3d),
  (0x37b5bb13b91bf7f7519535151f351919519f3319173d7539,0,0x3e3e3e3e3e3e3e3e),
  (0x37b5bb13b95b97f7519535151f351919519f3319173d7539,0,0x3f3f3f3f3f3f3f3f),
  (0x37b5bd13bf3bf7f75195351519351919519f3319173b7539,0,0x4040404040404040),
  (0x37b5bd13bf7bd7f75195351519351919519f3319173b7539,0,0x4141414141414141),
  (0x37b5bf13bd1bd7f7519535151b351919519f331917397539,0,0x4242424242424242),
  (0x37b5bf13bd5bb7f7519535151b351919519f331917397539,0,0x4343434343434343),
  (0x37f3f913fb1b51b757d535151935591951db333d17397539,0,0x4444444444444444),
  (0x37f3f913fb3b51b757d535151935591951db333d17397539,0,0x4545454545454545),
  (0x37f3f913fb5b51b757d535151935591951db333d17397539,0,0x4646464646464646),
  (0x37f3f913fb7b51b757d535151935591951db333d17397539,0,0x4747474747474747),
  (0x37f3fd13ff0b51b757d535151d35591951db333d173d7539,37,0x4f4e4d4c4b4a4948),
  (0x37f3fd13ff1b51b757d535151d35591951db333d173d7539,0,0x4848484848484848),
  (0x37f3fd13ff3b51b757d535151d35591951db333d173d7539,0,0x4949494949494949),
  (0x37f3fd13ff5b51b757d535151d35591951db333d173d7539,0,0x4a4a4a4a4a4a4a4a),
  (0x37f3fd13ff7b51b757d535151d35591951db333d173d7539,0,0x4b4b4b4b4b4b4b4b),
  (0x37f3fd13ff9b51b757d535151d35591951db333d173d7539,0,0x4c4c4c4c4c4c4c4c),
  (0x37f3fd13ffbb51b757d535151d35591951db333d173d7539,0,0x4d4d4d4d4d4d4d4d),
  (0x37f3fd13ffdb51b757d535151d35591951db333d173d7539,0,0x4e4e4e4e4e4e4e4e),
  (0x37f3fd13fffb51b757d535151d35591951db333d173d7539,0,0x4f4f4f4f4f4f4f4f),
  (0x37f7fb13f99b15b753d535151b35591951db337d173f7539,0,0x5050505050505050),
  (0x37f7fb13f9db15b753d535151b35591951db337d173f7539,0,0x5151515151515151),
  (0x37f7ff13fdbb15b753d535151f35591951db337d173b7539,0,0x5252525252525252),
  (0x37f7ff13fdfb15b753d535151f35591951db337d173b7539,0,0x5353535353535353),
  (0x519b99571ff1ff13193713737f359b93379f119117157539,0,0x5454545454545454),
  (0x519b99571ff1ff13193713737f359b97379f119117157539,0,0x5555555555555555),
  (0x519b99571ff1ff33191713737f359991379f119317177539,0,0x5656565656565656),
  (0x519b99571ff1ff33191713737f359995379f119317177539,0,0x5757575757575757),
  (0x519b99571ff1ff53197713737f359f93379f119517117539,0,0x5858585858585858),
  (0x519b99571ff1ff53197713737f359f97379f119517117539,0,0x5959595959595959),
  (0x519b99571ff1ff73195713737f359d91379f119717137539,0,0x5a5a5a5a5a5a5a5a),
  (0x519b99571ff1ff73195713737f359d95379f119717137539,0,0x5b5b5b5b5b5b5b5b),
  (0x519b99571ff1ff9319b713737f35939b379f1199171d7539,0,0x5c5c5c5c5c5c5c5c),
  (0x519b99571ff1ffb3199713737f359199379f119b171f7539,0,0x5d5d5d5d5d5d5d5d),
  (0x519b99571ff1ffd319f713737f35979f379f119d17197539,0,0x5e5e5e5e5e5e5e5e),
  (0x519b99571ff1fff319d713737f35959d379f119f171b7539,0,0x5f5f5f5f5f5f5f5f),
  (0x519bb9575ff1ff33191713737f359b90379f119317137539,16,0x6766656463626160),
  (0x519bb9575ff1ff73195713737f359f91379f119717177539,0,0x6868686868686868),
  (0x519bb9575ff1ff73195713737f359f93379f119717177539,0,0x6969696969696969),
  (0x519bb9575ff1ff73195713737f359f95379f119717177539,0,0x6a6a6a6a6a6a6a6a),
  (0x519bb9575ff1ff73195713737f359f97379f119717177539,0,0x6b6b6b6b6b6b6b6b),
  (0x519bd9571ff1ff9319b713737f359799379f1199171d7539,0,0x6c6c6c6c6c6c6c6c),
  (0x519bd9571ff1ffb3199713737f35959f379f119b171f7539,0,0x6d6d6d6d6d6d6d6d),
  (0x519bd9571ff1ffd319f713737f35939d379f119d17197539,0,0x6e6e6e6e6e6e6e6e),
  (0x519bd9571ff1fff319d713737f35919b379f119f171b7539,0,0x6f6f6f6f6f6f6f6f),
  (0x519bf9575ff1ff13193713737f359d99379f119117117539,0,0x7070707070707070),
  (0x519bf9575ff1ff13193713737f359d9d379f119117117539,0,0x7171717171717171),
  (0x519bf9575ff1ff53197713737f35999b379f119517157539,0,0x7272727272727272),
  (0x519bf9575ff1ff53197713737f35999f379f119517157539,0,0x7373737373737373),
  (0x51df0d577bf1fb931db713737b35909537db11dd171b7539,43,0x82807e7c7b797775),
  (0x51df1d573bf1fbf31dd713737b35999137db11db17197539,0,0x7474747474747474),
  (0x51df1d577bf1fb931db713737b35909537db11dd171b7539,0,0x7575757575757575),
  (0x51df1d577bf1fb931db713737b359f9537db11dd171b7539,0,0x7575757575757575),
  (0x51df3d573bf1fbb31d9713737b359f9137db11df171d7539,0,0x7676767676767676),
  (0x51df3d577bf1fb931db713737b35909537db11dd171b7539,0,0x7777777777777777),
  (0x51df3d577bf1fb931db713737b359d9537db11dd171b7539,0,0x7777777777777777),
  (0x51df5d573bf1fbf31dd713737b359d9137db11db17197539,0,0x7878787878787878),
  (0x51df5d577bf1fb931db713737b35909537db11dd171b7539,0,0x7979797979797979),
  (0x51df5d577bf1fb931db713737b359b9537db11dd171b7539,0,0x7979797979797979),
  (0x51df7d573bf1fbb31d9713737b359b9137db11df171d7539,0,0x7a7a7a7a7a7a7a7a),
  (0x51df7d577bf1fb931db713737b35909537db11dd171b7539,0,0x7b7b7b7b7b7b7b7b),
  (0x51df7d577bf1fb931db713737b35999537db11dd171b7539,0,0x7b7b7b7b7b7b7b7b),
  (0x51df9d577bf1fb931db713737b35979537db11dd171b7539,0,0x7c7c7c7c7c7c7c7c),
  (0x51df9d577bf1fbd31df713737b35939537db11d9171f7539,0,0x7d7d7d7d7d7d7d7d),
  (0x51dfbd577bf1fb931db713737b35959537db11dd171b7539,0,0x7e7e7e7e7e7e7e7e),
  (0x51dfbd577bf1fbd31df713737b35919537db11d9171f7539,0,0x7f7f7f7f7f7f7f7f),
  (0x51dfdd577bf1fb931db713737b35939537db11dd171b7539,0,0x8080808080808080),
  (0x51dfdd577bf1fbd31df713737b35979537db11d9171f7539,0,0x8181818181818181),
  (0x51dffd577bf1fb931db713737b35919537db11dd171b7539,0,0x8282828282828282),
  (0x51dffd577bf1fbd31df713737b35959537db11d9171f7539,0,0x8383838383838383),
  (0x73b09713d1397fd75db1715155350f3f15db77bb177d7539,44,0x93918f8d8b898785),
  (0x73b19313d5397dd75fb171515135df7f15db779b177b7539,0,0x8484848484848484),
  (0x73b19713d1397fd75db1715155350f3f15db77bb177d7539,0,0x8585858585858585),
  (0x73b19713d1397fd75db171515535ff3f15db77bb177d7539,0,0x8585858585858585),
  (0x73b39313d53979d75bb171515135bf7f15db77db177f7539,0,0x8686868686868686),
  (0x73b39713d1397fd75db1715155350f3f15db77bb177d7539,0,0x8787878787878787),
  (0x73b39713d1397fd75db171515535df3f15db77bb177d7539,0,0x8787878787878787),
  (0x73b59313d5397dd75fb1715151359f7f15db779b177b7539,0,0x8888888888888888),
  (0x73b59713d1397fd75db1715155350f3f15db77bb177d7539,0,0x8989898989898989),
  (0x73b59713d1397fd75db171515535bf3f15db77bb177d7539,0,0x8989898989898989),
  (0x73b79313d53979d75bb171515135ff7f15db77db177f7539,0,0x8a8a8a8a8a8a8a8a),
  (0x73b79713d1397fd75db1715155350f3f15db77bb177d7539,0,0x8b8b8b8b8b8b8b8b),
  (0x73b79713d1397fd75db1715155359f3f15db77bb177d7539,0,0x8b8b8b8b8b8b8b8b),
  (0x73b99713d1397bd759b1715155353f3f15db77fb17797539,0,0x8c8c8c8c8c8c8c8c),
  (0x73b99713d1397fd75db1715155357f3f15db77bb177d7539,0,0x8d8d8d8d8d8d8d8d),
  (0x73bb9713d1397bd759b1715155351f3f15db77fb17797539,0,0x8e8e8e8e8e8e8e8e),
  (0x73bb9713d1397fd75db1715155355f3f15db77bb177d7539,0,0x8f8f8f8f8f8f8f8f),
  (0x73bd9713d1397bd759b1715155357f3f15db77fb17797539,0,0x9090909090909090),
  (0x73bd9713d1397fd75db1715155353f3f15db77bb177d7539,0,0x9191919191919191),
  (0x73bf9713d1397bd759b1715155355f3f15db77fb17797539,0,0x9292929292929292),
  (0x73bf9713d1397fd75db1715155351f3f15db77bb177d7539,0,0x9393939393939393),
  (0x73f9d5139379739751f171515335ff9f159f773f17737539,0,0x9494949494949494),
  (0x73f9d5139379739751f171515335ffdf159f773f17737539,0,0x9595959595959595),
  (0x73f9d5139379779755f171515335bfbf159f777f17777539,0,0x9696969696969696),
  (0x73f9d5139379779755f171515335bfff159f777f17777539,0,0x9797979797979797),
  (0x73fbd113977979975bf1715157357fdf159f779f177d7539,0,0x9898989898989898),
  (0x73fbd11397797b9759f1715157355fbf159f77bf177f7539,0,0x9999999999999999),
  (0x73fbd11397797d975ff1715157353f9f159f77df17797539,0,0x9a9a9a9a9a9a9a9a),
  (0x73fbd11397797f975df1715157351fff159f77ff177b7539,0,0x9b9b9b9b9b9b9b9b),
  (0x73fdd5139379719753f1715153359f1f159f771f17717539,0,0x9c9c9c9c9c9c9c9c),
  (0x73fdd5139379719753f1715153359f3f159f771f17717539,0,0x9d9d9d9d9d9d9d9d),
  (0x73fdd5139379719753f1715153359f5f159f771f17717539,0,0x9e9e9e9e9e9e9e9e),
  (0x73fdd5139379719753f1715153359f7f159f771f17717539,0,0x9f9f9f9f9f9f9f9f),
  (0x73fdd5139379759757f171515335df0f159f775f17757539,17,0xa7a6a5a4a3a2a1a0),
  (0x73ffd1139779719753f171515735bf3f159f771f17757539,0,0xa8a8a8a8a8a8a8a8),
  (0x73ffd1139779719753f171515735bf7f159f771f17757539,0,0xa9a9a9a9a9a9a9a9),
  (0x73ffd1139779739751f1715157359f1f159f773f17777539,0,0xaaaaaaaaaaaaaaaa),
  (0x73ffd1139779739751f1715157359f5f159f773f17777539,0,0xabababababababab),
  (0x73ffd1139779759757f171515735ff3f159f775f17717539,0,0xacacacacacacacac),
  (0x73ffd1139779759757f171515735ff7f159f775f17717539,0,0xadadadadadadadad),
  (0x73ffd1139779779755f171515735df1f159f777f17737539,0,0xaeaeaeaeaeaeaeae),
  (0x73ffd1139779779755f171515735df5f159f777f17737539,0,0xafafafafafafafaf),
  (0x73ffd113977979975bf1715157353fbf159f779f177d7539,0,0xb0b0b0b0b0b0b0b0),
  (0x73ffd11397797b9759f1715157351f9f159f77bf177f7539,0,0xb1b1b1b1b1b1b1b1),
  (0x73ffd11397797d975ff1715157357fff159f77df17797539,0,0xb2b2b2b2b2b2b2b2),
  (0x73ffd11397797f975df1715157355fdf159f77ff177b7539,0,0xb3b3b3b3b3b3b3b3)]

def fullTable : List ℕ := [
  0x15991f57b9d7dd331b5357373935f3f773db55b1175d7539,
  0x15991f57f9d7dd331b5357373935f3f773db55b117597539,
  0x15995f5799d3dd731b1357373935f3f773db55b5175b7539,
  0x15995f57d9d3dd731b1357373935f3f773db55b5175f7539,
  0x15dd3b571dd1d9131f7357373d35f7f7739f55f717557539,
  0x15dd3b571dd5d9131f7357373d35f7f7739f55f717557539,
  0x15dd3b573dd3d9131f7357373d35f7f7739f55f717577539,
  0x15dd3b573dd7d9131f7357373d35f7f7739f55f717577539,
  0x15dd3b575dd1d9131f7357373d35f7f7739f55f717517539,
  0x15dd3b575dd5d9131f7357373d35f7f7739f55f717517539,
  0x15dd3b577dd3d9131f7357373d35f7f7739f55f717537539,
  0x15dd3b577dd7d9131f7357373d35f7f7739f55f717537539,
  0x15dd3b579dd9d9131f7357373d35f7f7739f55f7175d7539,
  0x15dd3b579ddbd9131f7357373d35f7f7739f55f7175d7539,
  0x15dd3b57bddbd9131f7357373d35f7f7739f55f7175f7539,
  0x15dd3b57bdddd9131f7357373d35f7f7739f55f7175f7539,
  0x15dd3b57ddddd9131f7357373d35f7f7739f55f717597539,
  0x15dd3b57dddfd9131f7357373d35f7f7739f55f717597539,
  0x15dd3b57fdd9d9131f7357373d35f7f7739f55f7175b7539,
  0x15dd3b57fddfd9131f7357373d35f7f7739f55f7175b7539,
  0x15dd7b571dd9d9531f3357373d35f7f7739f55f317517539,
  0x15dd7b571dddd9531f3357373d35f7f7739f55f317517539,
  0x15dd7b573dd1d9531f3357373d35f7f7739f55f317537539,
  0x15dd7b573dd3d9531f3357373d35f7f7739f55f317537539,
  0x15dd7b573dd5d9531f3357373d35f7f7739f55f317537539,
  0x15dd7b573dd7d9531f3357373d35f7f7739f55f317537539,
  0x15dd7b575ddbd9531f3357373d35f7f7739f55f317557539,
  0x15dd7b575ddfd9531f3357373d35f7f7739f55f317557539,
  0x15dd7b577dd1d9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577dd3d9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577dd5d9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577dd7d9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577dd9d9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577ddbd9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577dddd9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577ddfd9531f3357373d35f7f7739f55f317577539,
  0x37b1b113b39b93f75595351515351919519f335917337539,
  0x37b1b113b39bd3f75595351515351919519f335917337539,
  0x37b1b313b1fb13f75595351517351919519f335917317539,
  0x37b1b313b1fb33f75595351517351919519f335917317539,
  0x37b1b313b1fb53f75595351517351919519f335917317539,
  0x37b1b313b1fb73f75595351517351919519f335917317539,
  0x37b1b313b1fb93f75595351517351919519f335917317539,
  0x37b1b313b1fbb3f75595351517351919519f335917317539,
  0x37b1b313b1fbd3f75595351517351919519f335917317539,
  0x37b1b313b1fbf3f75595351517351919519f335917317539,
  0x37b1b513b7dbb3f75595351511351919519f335917377539,
  0x37b1b513b7dbf3f75595351511351919519f335917377539,
  0x37b1b713b5bb13f75595351513351919519f335917357539,
  0x37b1b713b5bb33f75595351513351919519f335917357539,
  0x37b1b713b5bb53f75595351513351919519f335917357539,
  0x37b1b713b5bb73f75595351513351919519f335917357539,
  0x37b5b113b3fb37f75195351515351919519f331917377539,
  0x37b5b113b3fb77f75195351515351919519f331917377539,
  0x37b5b313b1db17f75195351517351919519f331917357539,
  0x37b5b313b1db57f75195351517351919519f331917357539,
  0x37b5b513b7bb37f75195351511351919519f331917337539,
  0x37b5b513b7bb77f75195351511351919519f331917337539,
  0x37b5b713b59b17f75195351513351919519f331917317539,
  0x37b5b713b59b57f75195351513351919519f331917317539,
  0x37b5b913bb3b97f7519535151d351919519f3319173f7539,
  0x37b5b913bb7bb7f7519535151d351919519f3319173f7539,
  0x37b5bb13b91bf7f7519535151f351919519f3319173d7539,
  0x37b5bb13b95b97f7519535151f351919519f3319173d7539,
  0x37b5bd13bf3bf7f75195351519351919519f3319173b7539,
  0x37b5bd13bf7bd7f75195351519351919519f3319173b7539,
  0x37b5bf13bd1bd7f7519535151b351919519f331917397539,
  0x37b5bf13bd5bb7f7519535151b351919519f331917397539,
  0x37f3f913fb1b51b757d535151935591951db333d17397539,
  0x37f3f913fb3b51b757d535151935591951db333d17397539,
  0x37f3f913fb5b51b757d535151935591951db333d17397539,
  0x37f3f913fb7b51b757d535151935591951db333d17397539,
  0x37f3fd13ff1b51b757d535151d35591951db333d173d7539,
  0x37f3fd13ff3b51b757d535151d35591951db333d173d7539,
  0x37f3fd13ff5b51b757d535151d35591951db333d173d7539,
  0x37f3fd13ff7b51b757d535151d35591951db333d173d7539,
  0x37f3fd13ff9b51b757d535151d35591951db333d173d7539,
  0x37f3fd13ffbb51b757d535151d35591951db333d173d7539,
  0x37f3fd13ffdb51b757d535151d35591951db333d173d7539,
  0x37f3fd13fffb51b757d535151d35591951db333d173d7539,
  0x37f7fb13f99b15b753d535151b35591951db337d173f7539,
  0x37f7fb13f9db15b753d535151b35591951db337d173f7539,
  0x37f7ff13fdbb15b753d535151f35591951db337d173b7539,
  0x37f7ff13fdfb15b753d535151f35591951db337d173b7539,
  0x519b99571ff1ff13193713737f359b93379f119117157539,
  0x519b99571ff1ff13193713737f359b97379f119117157539,
  0x519b99571ff1ff33191713737f359991379f119317177539,
  0x519b99571ff1ff33191713737f359995379f119317177539,
  0x519b99571ff1ff53197713737f359f93379f119517117539,
  0x519b99571ff1ff53197713737f359f97379f119517117539,
  0x519b99571ff1ff73195713737f359d91379f119717137539,
  0x519b99571ff1ff73195713737f359d95379f119717137539,
  0x519b99571ff1ff9319b713737f35939b379f1199171d7539,
  0x519b99571ff1ffb3199713737f359199379f119b171f7539,
  0x519b99571ff1ffd319f713737f35979f379f119d17197539,
  0x519b99571ff1fff319d713737f35959d379f119f171b7539,
  0x519bb9575ff1ff33191713737f359b91379f119317137539,
  0x519bb9575ff1ff33191713737f359b93379f119317137539,
  0x519bb9575ff1ff33191713737f359b95379f119317137539,
  0x519bb9575ff1ff33191713737f359b97379f119317137539,
  0x519bb9575ff1ff33191713737f359b99379f119317137539,
  0x519bb9575ff1ff33191713737f359b9b379f119317137539,
  0x519bb9575ff1ff33191713737f359b9d379f119317137539,
  0x519bb9575ff1ff33191713737f359b9f379f119317137539,
  0x519bb9575ff1ff73195713737f359f91379f119717177539,
  0x519bb9575ff1ff73195713737f359f93379f119717177539,
  0x519bb9575ff1ff73195713737f359f95379f119717177539,
  0x519bb9575ff1ff73195713737f359f97379f119717177539,
  0x519bd9571ff1ff9319b713737f359799379f1199171d7539,
  0x519bd9571ff1ffb3199713737f35959f379f119b171f7539,
  0x519bd9571ff1ffd319f713737f35939d379f119d17197539,
  0x519bd9571ff1fff319d713737f35919b379f119f171b7539,
  0x519bf9575ff1ff13193713737f359d99379f119117117539,
  0x519bf9575ff1ff13193713737f359d9d379f119117117539,
  0x519bf9575ff1ff53197713737f35999b379f119517157539,
  0x519bf9575ff1ff53197713737f35999f379f119517157539,
  0x51df1d573bf1fbf31dd713737b35999137db11db17197539,
  0x51df1d577bf1fb931db713737b359f9537db11dd171b7539,
  0x51df3d573bf1fbb31d9713737b359f9137db11df171d7539,
  0x51df3d577bf1fb931db713737b359d9537db11dd171b7539,
  0x51df5d573bf1fbf31dd713737b359d9137db11db17197539,
  0x51df5d577bf1fb931db713737b359b9537db11dd171b7539,
  0x51df7d573bf1fbb31d9713737b359b9137db11df171d7539,
  0x51df7d577bf1fb931db713737b35999537db11dd171b7539,
  0x51df9d577bf1fb931db713737b35979537db11dd171b7539,
  0x51df9d577bf1fbd31df713737b35939537db11d9171f7539,
  0x51dfbd577bf1fb931db713737b35959537db11dd171b7539,
  0x51dfbd577bf1fbd31df713737b35919537db11d9171f7539,
  0x51dfdd577bf1fb931db713737b35939537db11dd171b7539,
  0x51dfdd577bf1fbd31df713737b35979537db11d9171f7539,
  0x51dffd577bf1fb931db713737b35919537db11dd171b7539,
  0x51dffd577bf1fbd31df713737b35959537db11d9171f7539,
  0x73b19313d5397dd75fb171515135df7f15db779b177b7539,
  0x73b19713d1397fd75db171515535ff3f15db77bb177d7539,
  0x73b39313d53979d75bb171515135bf7f15db77db177f7539,
  0x73b39713d1397fd75db171515535df3f15db77bb177d7539,
  0x73b59313d5397dd75fb1715151359f7f15db779b177b7539,
  0x73b59713d1397fd75db171515535bf3f15db77bb177d7539,
  0x73b79313d53979d75bb171515135ff7f15db77db177f7539,
  0x73b79713d1397fd75db1715155359f3f15db77bb177d7539,
  0x73b99713d1397bd759b1715155353f3f15db77fb17797539,
  0x73b99713d1397fd75db1715155357f3f15db77bb177d7539,
  0x73bb9713d1397bd759b1715155351f3f15db77fb17797539,
  0x73bb9713d1397fd75db1715155355f3f15db77bb177d7539,
  0x73bd9713d1397bd759b1715155357f3f15db77fb17797539,
  0x73bd9713d1397fd75db1715155353f3f15db77bb177d7539,
  0x73bf9713d1397bd759b1715155355f3f15db77fb17797539,
  0x73bf9713d1397fd75db1715155351f3f15db77bb177d7539,
  0x73f9d5139379739751f171515335ff9f159f773f17737539,
  0x73f9d5139379739751f171515335ffdf159f773f17737539,
  0x73f9d5139379779755f171515335bfbf159f777f17777539,
  0x73f9d5139379779755f171515335bfff159f777f17777539,
  0x73fbd113977979975bf1715157357fdf159f779f177d7539,
  0x73fbd11397797b9759f1715157355fbf159f77bf177f7539,
  0x73fbd11397797d975ff1715157353f9f159f77df17797539,
  0x73fbd11397797f975df1715157351fff159f77ff177b7539,
  0x73fdd5139379719753f1715153359f1f159f771f17717539,
  0x73fdd5139379719753f1715153359f3f159f771f17717539,
  0x73fdd5139379719753f1715153359f5f159f771f17717539,
  0x73fdd5139379719753f1715153359f7f159f771f17717539,
  0x73fdd5139379759757f171515335df1f159f775f17757539,
  0x73fdd5139379759757f171515335df3f159f775f17757539,
  0x73fdd5139379759757f171515335df5f159f775f17757539,
  0x73fdd5139379759757f171515335df7f159f775f17757539,
  0x73fdd5139379759757f171515335df9f159f775f17757539,
  0x73fdd5139379759757f171515335dfbf159f775f17757539,
  0x73fdd5139379759757f171515335dfdf159f775f17757539,
  0x73fdd5139379759757f171515335dfff159f775f17757539,
  0x73ffd1139779719753f171515735bf3f159f771f17757539,
  0x73ffd1139779719753f171515735bf7f159f771f17757539,
  0x73ffd1139779739751f1715157359f1f159f773f17777539,
  0x73ffd1139779739751f1715157359f5f159f773f17777539,
  0x73ffd1139779759757f171515735ff3f159f775f17717539,
  0x73ffd1139779759757f171515735ff7f159f775f17717539,
  0x73ffd1139779779755f171515735df1f159f777f17737539,
  0x73ffd1139779779755f171515735df5f159f777f17737539,
  0x73ffd113977979975bf1715157353fbf159f779f177d7539,
  0x73ffd11397797b9759f1715157351f9f159f77bf177f7539,
  0x73ffd11397797d975ff1715157357fff159f77df17797539,
  0x73ffd11397797f975df1715157355fdf159f77ff177b7539]

def ep : List ℕ := [
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xacc000af0055ffaa0afffaccf00033330c03ff3cccccc,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0xffffffffffff00550afffacc000000000000ffffffff0,
  0xacc000afffaa000000000000ffff00000000fffffffff,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff0000caaaa533000000000000fffffffff,
  0x533aaaacffff000000000000000000000000fffffffff,
  0xffffffffffff336605fff533000000000000fffffffff,
  0x5330005f3366000000000000000000000000fffffffff,
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff0000fffffffffffff000ccccf3fc000000000,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffffffaaf5000533000000000000ffffffff0,
  0x533fff500055000000000000ffff00000000fffffffff,
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x550afffaccffffffffffff00000000f,
  0xacc000afffaaffffffffffff0000ffffffff000000000,
  0xffffffffffffffffffffffff00009633aea8000000000,
  0xffffffffffffaae8a6ccf,
  0xffffffffffffffffffffffffcaaa3333f3fc000000000,
  0xffffffff0000ffffffffffff0fff33330c03000000000,
  0xffff00000000ffffffffffffff3ccccc3,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0xffff000000000000f000ccccf3fcfffffffff,
  0xccccf0fff000ffffffffffffffffffff0,
  0xfff000f0ccccffffffffffffffff00000000000000000,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000ffffffffffff000000000]

def om : List ℕ := [
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0x9c3ff093aabb55eec90ff9c3cff03c3cf00300fcc3c35,
  0xfffffffffffffffffffff,
  0x0,
  0x0,
  0xffff55bbc60ff63cffff00000000ffff0000c,
  0x63cff063aaeeffff000000000fff0000ffff00000000f,
  0xfffffffffffffffffffff,
  0xfffffffffffffffffffff,
  0xffffffff00000000ffff0000000000000000f,
  0xffffffff00000000ffff0000000000000000f,
  0xffffffffffff000000000000000000000000fffffffff,
  0xffffffffffffffffffffffff000000000,
  0xffaa6c666999000000000000000000000,
  0x99966636ffaa000000000000000000000000000000000,
  0x9678360ff9c300000000000000000000f,
  0x9c3ff06c692d000000000000ffff00000000000000000,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xfff0fffaaffff000000003ff0c3c3f003ffffffff0,
  0xffffffffffff000000000000000000000000fffffffff,
  0xffffffffffffffffffffffff000000000,
  0xffffffffffff000000000000000000000000fffffffff,
  0xffffffffffffffffffffffff000000000,
  0xfffffffffffffffffffff,
  0xfffffffffffffffffffff,
  0xffff55bb39f009c3ffff00000000ffff00003,
  0x9c300f9caaeeffff00000000f0000000ffff00000000f,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000fffffffff,
  0xffffaa44c60ff63cffff00000000ffff00003,
  0x63cff0635511ffff00000000f0000000ffff00000000f,
  0xfffe299659afffffffff,
  0xffffffffffff665a1e66c,
  0xffff0000000000006666993cfc00fffffffff,
  0xfff0f0055ffff00000000c00fc3c3f003ffffffff0,
  0xffff0055f0fff0000000ffffffff00fc3c3c9,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000fffffffff,
  0xfff0f0055ffff000000003ff03c3c0ffcffffffff0,
  0xffffffff00003c3c0ffff0000000ffffffff0000ffffc,
  0xffff03c3c0000ffffffff0fffffff0000ffffffff0,
  0xffffffff000000000000ffffffffffffffff0,
  0xffffffffffff000000000000000000000000fffffffff,
  0xffffffffffffffffffffffff000000000]

def va : List ℕ := [
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0x0,
  0x0,
  0xf00000f0ffffffff0f000f00ffffff0000000000ff00f,
  0x0,
  0x0,
  0x0,
  0xffffffffffffffff0f000f00ffffffffffff000000000,
  0xf00000f0ffffffffffffffff000000000000fffffffff,
  0x0,
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0x0,
  0xffffffffffff0000ff0f0f00ffffffffffff000000000,
  0xf00f00ff0000ffffffffffff000000000000fffffffff,
  0xffffffffffff00fff0fff0ffffffffffffff000000000,
  0xfffff0f00ffffffffffffff000000000000fffffffff,
  0x0,
  0x0,
  0xffffffffffffffffff000000fffffffff,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xffffffffffffffff0f000f00ffffffffffff000000000,
  0xf00000f0ffffffffffffffff000000000000fffffffff,
  0x0,
  0x0,
  0xffffffffffffffff0f000f00ffffffffffff000000000,
  0xf00000f0ffffffffffffffff000000000000fffffffff,
  0xffffffffffff0000ff000fc3fffffffff,
  0xffffffffffff000000000000fffffffffffff0c3ff000,
  0xffffffffffffff0000fffffffffffffff,
  0xffffffffffffffffff000000fffffffff,
  0xffffffffffff000000000000ffffffffffff0000ff00f,
  0x0,
  0x0,
  0xffffffffffffffffff000000fffffffff,
  0xffffffffffffff00ffffffffffffffffffff000000000,
  0xffffffffff00ffffffffffff000000000000fffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0x0]

def reverseIndex : List ℕ := [
  0xcb42b5b40fd65928132abd5cd73ee1505b12c5049fa66978a3facdac670ef1a0ebe2d5542f7679c833caddfcf7de01f07bb2e5a4bf468918c39aed4c87ae11400b82f5f44f169968536afd9c177e21909b520544dfe6a9b8e33a0deca74e31e02b2215946fb6b908730a1d3c371e4130bbf225e4ff86c95803da2d8cc7ee51804bc235348f56d9a893aa3ddc57be61d0db9245841f26e9f8237a4d2ce78e71206b6255d4aff6f948b34a5d7c775e8170fb3265243fc60998431a6dcc072e91c08b027574cf9619e8d3ea7d1c97fea1101bd285c45f66293863ba8d6c27ceb160aba29514ef363988f38a9dbcb79ec1b03b72a5647f0649d8835aad0c476ed100,
  0x214ef7ccbdfaf3581966afa435922bb0117e677cad2a630809961f5425c29b6001aed72c9d5ad3b8f9c68f0415f20b10f1de47dc8d8a4368e9f6ffb405227bc0e10eb78c7dbab318d9266f64f552eb70d13e273c6dea23c8c956df14e5825b20c16e97ec5d1a9378b9864fc4d5b2cbd0b19e079c4d4a0328a9b6bf74c5e23b80a1ce774c3d7a73d899e62f24b512ab3091fee7fc2daae38889169fd4a5421be0812e57ac1dda533879460f8495728b90715ec75c0d0ac3e869767f3485a2fb40618e370cfd3a339859a6efe475d26bf051bea7bced6aa34849d65f946502dba041ee176cdd9a13f83906cf4455324b50311e871ccdca83a829363ff44562bb00,
  0x449dba0bc0c9d6577c3532e378e1ceafb4cdaabb30f9c607ec652293e811be5f24fd9a6ba029b6b75c9512435841ae0f942d8a1b1059a667ccc502f3c8719ebf045d7acb808996173cf5f2a338a18e6f748d6a7bf0b986c7ac25e253a8d17e1fe4bd5a2b60e976771c55d20318016ecf54ed4adbd01966278c85c2b388315e7fc41d3a8b404956d7fcb5b263f8614e2f344d2a3bb07946876ce5a21368913edfa47d1aeb20a93637dc1592c3d8c12e8f14ad0a9b90d926e74c45827348f11e3f84ddfa4b00091697bc757223b8210eeff40deafb703906472ca562d32851fe9f643ddaabe069f6f79cd552839881ee4fd46dca5b5099e6a70c05423308b1deff,
  0x2e91b8f352a57c27b6f9809b5a8dc44f3e61484362750c77c6c910eb6a5d549f4e31d89372459cc7d699a03b7a2de4ef5e0168e382152c17e669308b8afd743f6ed1f83392e5bc67f639c0db9acd048f7ea18883a2b54cb70609502baa9d94df8e7118d3b285dc0716d9e07bba6d242f9e41a823c2556c5726a970cbca3db47fae113873d225fca73679001bda0d44cfbee1c8c3e2f58cf74649906beaddd41fceb15813f2c51c47561920bbfaad646fde81e8630295ac9766e9b00b0a7df4bfee5178b312653ce776b9405b1a4d840ffe2108032235cc378689d0ab2a1d145f0ef1985332055c87965960fb3aeda4af1ec128a342d5ecd7a629f04b4abd34ff]
def digit (R i : ℕ) := R/2^(4*i)%16
def fill (R z i : ℕ) := if digit R i = 0 then z else digit R i
def resolved (R z i : ℕ) :=
  if (i=18 ∨ i=19) ∧ digit R i=0 then 16-fill R z (i+25) else fill R z i
def options (k : ℕ) : List ℕ := if k=0 then [1] else [1,3,5,7,9,11,13,15]
def slot (W z : ℕ) := W/2^(8*(z/2))%256

def fine (r : ℕ × ℕ × ℕ) : Prop :=
  r.2.1 < 48 ∧
  (∀ i ∈ List.range 48, digit r.1 i=0 → i=18 ∨ i=19 ∨ (i=r.2.1 ∧ i≠0)) ∧
  (∀ z ∈ options r.2.1, slot r.2.2 z<180 ∧
    ∀ i ∈ List.range 48,
    digit (fullTable.getD (slot r.2.2 z) 0) i = resolved r.1 z i)

instance (r : ℕ × ℕ × ℕ) : Decidable (fine r) := by unfold fine;infer_instance

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem complete : ∀ r ∈ rawTable, fine r := by decide +kernel

def bit (w k : ℕ) := if w.testBit k then 1 else 0
def coherent (k i : ℕ) : Prop :=
  let d := digit (fullTable.getD k 0) i
  bit (ep.getD i 0) k = d%8/2%2 ∧
  bit (om.getD i 0) k = (d%8+1)/4%2 ∧
  bit (va.getD i 0) k = d/8
instance (k i : ℕ) : Decidable (coherent k i) := by unfold coherent;dsimp only;infer_instance

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem transpose : ∀ k ∈ List.range 180, ∀ i ∈ List.range 48, coherent k i := by
  decide +kernel

def foldX (n : ℕ) (g : ℕ → ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun i a => a ^^^ g i) n

def bitsOf (mask : ℕ) := foldX 48 fun i => foldX (i+1) fun j =>
  if mask.testBit (i*(i+1)/2+j) then
    (ep.getD i 0 &&& ep.getD j 0) ^^^ (om.getD i 0 &&& va.getD j 0) ^^^
      (om.getD j 0 &&& va.getD i 0) else 0

end SignTwo

namespace SignTwo

def unit (x : ℕ) := x / 2^(order x)
def atom (x : ℕ) := 8*(order x%2)+unit x%8
theorem splitAt {x : ℕ} (hx : 0 < x) :
    2^(order x)*unit x = x ∧ unit x % 2=1 := by
  have div : 2^order x ∣ x := (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl
  have e : 2^(order x)*unit x=x := Nat.mul_div_cancel' div
  refine ⟨e,?_⟩
  have k : ¬2∣unit x := by
    intro h
    have d : 2^(order x+1) ∣ x := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq e)
    have z : order x+1 ≤ order x := (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mp d
    omega
  omega

theorem decomp {x u r : ℕ} (hu : u%2=1) (e : x=2^r*u) :
    order x=r ∧ unit x=u := by
  have t : order x=r := by
    rw [order,e,Nat.factorization_mul (by positivity) (by omega)]
    change (2^r).factorization 2 + u.factorization 2=r
    rw [Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (show ¬2∣u by omega),add_zero]
  exact ⟨t,by rw [unit,t,e,Nat.mul_div_cancel_left _ (by positivity)]⟩

def cap (k : ℕ) (x : ℤ) :=
  let m := 2^k
  let a := (x%(m:ℕ)).toNat
  let d := Nat.gcd a m
  if 8*d ≤ m then 8*(d%3-1)+a/d%8 else 0

theorem capEq {x y : ℤ} {k : ℕ} (h : x ≡ y [ZMOD (2:ℤ)^k]) : cap k x=cap k y := by
  unfold Int.ModEq at h
  unfold cap
  dsimp only
  push_cast
  rw [h]

theorem gcdpow {x : ℕ} (hx : 0<x) (k : ℕ) :
    Nat.gcd x (2^k)=2^(min (order x) k) := by
  obtain ⟨a,b⟩ := splitAt hx
  by_cases u : k ≤ order x
  · rw [min_eq_right u,Nat.gcd_eq_right
      ((Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mpr u)]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge u)
  have c : (unit x).Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣unit x)).symm
  rw [min_eq_left (by omega),pow_add]
  calc
    _ = Nat.gcd (2^order x*unit x) (2^order x*2^d) := by rw [a]
    _ = _ := by rw [Nat.gcd_mul_left,(c.pow_right d).gcd_eq_one,mul_one]

theorem readCap {x k : ℕ} (hx : 0<x) (hk : k≤11) :
    cap k x = if order x+3≤k then atom x else 0 := by
  have eq : ((x:ℤ) % ((2^k:ℕ):ℤ)).toNat=x%(2^k) := by
    rw [←Int.natCast_emod,Int.toNat_natCast]
  have g : Nat.gcd (x%(2^k)) (2^k)=2^(min (order x) k) :=
    (Nat.mod_modEq x (2^k)).gcd_eq.trans (gcdpow hx k)
  unfold cap
  dsimp only
  rw [eq,g]
  have b : 8*2^(min (order x) k) ≤ (2:ℕ)^k ↔ order x+3 ≤ k := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,Nat.pow_le_pow_iff_right (by decide : 1<2)]
    omega
  rw [if_congr b rfl rfl]
  split
  next le =>
    rw [min_eq_left (by omega)]
    have t : (2^order x)%3-1=order x%2 :=
      (by decide +kernel : ∀ i : Fin 12, (2^i.val)%3-1=i.val%2) ⟨order x,by omega⟩
    have a : x%2^k/2^order x%8=unit x%8 := by
      have e : 2^k = 2^(order x)*2^(k-order x) := by
        rw [←pow_add,Nat.add_sub_of_le (by omega)]
      have d : 8 ∣ 2^(k-order x) := pow_dvd_pow 2 (by omega : 3≤k-order x)
      rw [e,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ d]
      rfl
    rw [t,a,atom]
  · rfl

theorem capZeros {x : ℕ} (hx : 0<x) (eq : cap 11 x=0) : 256∣x := by
  rw [readCap hx le_rfl] at eq
  have u := (splitAt hx).2
  have k : 8≤order x := by unfold atom at eq;split at eq <;> omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mpr k

theorem capSound {k n : ℕ} (hn : 0<n) (hk : k≤11) (h : cap k n≠0) :
    cap k n = atom n := by
  rw [readCap hn hk] at h ⊢
  split at h <;> simp_all

theorem atomMul {n : ℕ} (hn : 0<n) (r : ℕ) :
    atom (2^r*n)=8*((r%2+atom n/8)%2)+atom n%8 := by
  obtain ⟨a,b⟩ := splitAt hn
  have e : 2^r*n=2^(r+order n)*unit n := by rw [pow_add,mul_assoc,a]
  obtain ⟨u,v⟩ := decomp b e
  unfold atom
  rw [u,v]
  omega

end SignTwo

namespace SignTwo

def roots : List ℤ := [-3,-1,1,3]
def multiplier (d : ℤ) : ℕ := if d=1 ∨ d= -1 then 29 else 19

theorem rootData {d : ℤ} (hd : d ∈ roots) :
    f d=0 ∧ ∃ h j : ℤ, lin d=16*h ∧ quad d=4*j ∧ h%2=1 ∧
      ((h=3 ∧ multiplier d=29) ∨ (h=45 ∧ multiplier d=19)) := by
  simp [roots] at hd
  rcases hd with hd|hd|hd|hd <;> subst d <;>
    first
    | exact ⟨by decide,3,7,by decide⟩
    | exact ⟨by decide,3,-7,by decide⟩
    | exact ⟨by decide,45,441,by decide⟩
    | exact ⟨by decide,45,-441,by decide⟩

theorem spread {Y : ℕ} (oy : Y%2=1) :
    ∃ d ∈ roots, ∃ w : ℕ, (Y:ℤ)=d+8*w := by
  let d : ℤ := ((Y+3)%8:ℕ)- (3:ℤ)
  refine ⟨d,?_,(Y+3)/8,by unfold d;omega⟩
  simp [roots,d];omega

theorem divisible {r w : ℕ} {T R : ℤ} (odd : R%2=1)
    (e : (8*w:ℕ)*R=(2:ℤ)^r*T) : 2^r ∣ 8*w := by
  have t := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] at t
  have c := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣R.natAbs)
  exact (c.pow_left r).dvd_of_dvd_mul_right ⟨T.natAbs,t⟩

theorem large {X Y : ℕ} (eq : F Y=4*F X) (px : 0<X) (dx : X%128=0)
    (oy : Y%2=1) :
    ∃ (r a b : ℕ) (d : ℤ), 7 ≤ r ∧ a%2=1 ∧ d ∈ roots ∧ X=2^r*a ∧
      (Y:ℤ)=d+(2:ℤ)^r*b ∧ b%32=multiplier d*a%32 := by
  obtain ⟨d,hd,w,wy⟩ := spread oy
  obtain ⟨fd,h,j,lh,qj,oh,code⟩ := rootData hd
  obtain ⟨sx,oa⟩ := splitAt px
  let r := order X
  let a := unit X
  have high : 7≤r := (Nat.prime_two.pow_dvd_iff_le_factorization px.ne').mp
    (Nat.dvd_of_mod_eq_zero dx : 128 ∣ X)
  have x : X=2^r*a := sx.symm
  have xx : (X:ℤ)=(2:ℤ)^r*a := by exact_mod_cast x
  let c := (2:ℤ)^(r-7)
  have pr : (2:ℤ)^r=128*c := by
    unfold c
    rw [show (128:ℤ)=(2:ℤ)^7 by rfl,←pow_add,Nat.add_sub_of_le high]
  have nz : (16:ℤ)*2^r≠0 := by positivity
  obtain ⟨u,e⟩ := taylor 0 X
  rw [zero_add,show f 0=0 by decide,show lin 0= -36 by decide,show quad 0=0 by decide,xx] at e
  let T := -9*(a:ℤ)+32*(c*2^r*(a:ℤ)^3*u)
  have scale : f Y=16*(2:ℤ)^r*T := by
    rw [curve eq,xx,e]
    unfold T;rw [pr];ring
  obtain ⟨s,fy⟩ := taylor d (8*(w:ℤ))
  rw [←wy,fd,lh,qj] at fy
  let R := h+2*w*j+4*(w:ℤ)^2*s
  have orr : R%2=1 := by
    rw [show R=h+2*((w:ℤ)*j+2*(w:ℤ)^2*s) by unfold R;ring]
    omega
  have mul : ((8*w:ℕ):ℤ)*R=(2:ℤ)^r*T := by
    apply mul_left_cancel₀ (show (16:ℤ) ≠ 0 by decide)
    rw [←mul_assoc 16 (2^r),←scale,fy]
    unfold R;push_cast;ring
  obtain ⟨b,hb⟩ := divisible orr mul
  have y : (Y:ℤ)=d+(2:ℤ)^r*b := by rw [wy];congr 1;exact_mod_cast hb
  refine ⟨r,a,b,d,high,oa,hd,x,y,?_⟩
  obtain ⟨v,q⟩ := taylor d ((2:ℤ)^r*b)
  rw [←y,fd,lh,qj] at q
  have step : h*b+32*(c*(b:ℤ)^2*(j+32*c*b*v))=T := by
    apply mul_left_cancel₀ nz
    rw [←scale,q,pr]
    ring
  unfold T at step
  rcases code with ⟨rfl,z⟩|⟨rfl,z⟩ <;> rw [z] <;> omega

end SignTwo

namespace SignTwo

abbrev Form := ℤ × ℤ × ℤ
def forms : List Form := [
    (0,0,2),(0,0,3),(0,0,5),(0,0,7),(1,0,0),(0,1,0),
    (1,0,-1),(1,0,1),(0,1,-1),(0,1,1),(-1,1,0),(1,1,0),
    (1,0,-2),(1,0,2),(0,1,-2),(0,1,2),(-1,1,-1),(-1,1,1),
    (1,1,-1),(1,1,1),(1,0,-3),(1,0,3),(0,1,-3),(-1,1,-2),
    (-1,1,2),(1,1,-2),(1,1,2),(2,1,0),(4,-1,0),(2,1,-1),
    (2,1,1),(-1,2,-1),(-1,2,1),(2,-1,1),(2,-1,-1),(1,1,-3),
    (1,1,3),(-1,1,-3),(2,1,-3),(2,1,3),(-1,2,-3),(-1,2,3),
    (2,-1,3),(4,-1,9),(4,-1,-9),(-1,2,0),(2,-1,2),(2,-1,-2)]

def expr (x y : ℤ) (w : Form) : ℤ := w.1*x+w.2.1*y+w.2.2
def row (X Y : ℕ) : List ℕ :=
  [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]

theorem agreement {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X) :
    (row X Y).map (fun t : ℕ => (t:ℤ)) = forms.map (expr X Y) := by
  simp only [row,forms,List.map_cons,List.map_nil,List.cons.injEq,expr]
  norm_num
  repeat' first | apply And.intro | rfl | trivial | omega

private theorem grab {α : Type} (l : List α) (a : α) {n : ℕ}
    (t : n<l.length) : l.getD n a = l[n] := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem t];rfl
private theorem miss {α : Type} (l : List α) (a : α) {n : ℕ}
    (t : l.length≤n) : l.getD n a = a := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none t];rfl

theorem rowPos {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X) (i : ℕ) :
    0 < (row X Y).getD i 1 := by
  by_cases t : i < (row X Y).length
  · rw [grab _ _ t]
    exact lines gap le _ (List.getElem_mem t)
  · rw [miss _ _ (Nat.le_of_not_gt t)]
    decide

def axis (i : ℕ) : Form := forms.getD i (0,0,1)
theorem evaluate {X Y i : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X) (hi : i<48) :
    ((row X Y).getD i 1 : ℤ) = expr X Y (axis i) := by
  have a : i < (row X Y).length := hi
  have b : i < forms.length := hi
  have c := agreement gap le
  have e : i < ((row X Y).map (fun t : ℕ => (t:ℤ))).length := by rw [List.length_map];exact a
  have r := congrArg (fun v : List ℤ => v.getD i 1) c
  rw [grab _ _ e,grab (forms.map (expr X Y)) 1 (n:=i) (by rw [List.length_map];exact b),
    List.getElem_map,List.getElem_map] at r
  rw [axis,grab _ _ a,grab _ _ b]
  exact r

def pack : List ℕ → ℕ
  | [] => 0
  | a :: xs => a+16*pack xs

theorem packed {L : List ℕ} (bd : ∀ x∈L, x<16) (i : ℕ) (hi : i<L.length) :
    digit (pack L) i = L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    have ha := bd a (by simp)
    cases i with
    | zero => simp [pack,digit,Nat.mod_eq_of_lt ha]
    | succ i =>
      have t : i < xs.length := by simpa using hi
      have u : (a+16*pack xs)/16=pack xs := by
        rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add]
      rw [List.getElem_cons_succ,←ih (fun x hx => bd _ (by simp [hx])) i t]
      unfold digit
      rw [pack,show 4*(i+1)=4+4*i by omega,pow_add,←Nat.div_div_eq_div_mul,
        show (2:ℕ)^4=16 by rfl,u]

theorem packedForms (g : Form → ℕ) (bound : ∀ t∈forms, g t<16)
    {i : ℕ} (hi : i<48) : digit (pack (forms.map g)) i=g (axis i) := by
  have h : i<forms.length := hi
  have e : i<(forms.map g).length := by rw [List.length_map];exact h
  rw [packed (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact bound y hy) _ e,List.getElem_map,axis,grab _ _ h]

theorem capBound (k : ℕ) (x : ℤ) : cap k x<16 := by
  unfold cap
  dsimp only
  split <;> omega

def rawList : List ℕ := rawTable.map Prod.fst
def low (x y : ℕ) := pack (forms.map (fun w => cap 11 (expr x y w)))

theorem lowDigit (x y : ℕ) {i : ℕ} (hi : i<48) :
    digit (low x y) i = cap 11 (expr x y (axis i)) :=
  packedForms _ (fun _ _ => capBound _ _) hi

def shift (s w : ℕ) := if w=0 then 0 else 8*((s+w/8)%2)+w%8
def observed (a b s : ℕ) (d : ℤ) (w : Form) : ℕ :=
  let t := w.2.1*d + w.2.2
  if t=0 then shift s (cap 5 (w.1*a+w.2.1*b)) else cap 7 t
def high (a b s : ℕ) (d : ℤ) := pack (forms.map (observed a b s d))

theorem highDigit (a b s : ℕ) (d : ℤ) {i : ℕ} (hi : i<48) :
    digit (high a b s d) i = observed a b s d (axis i) := by
  apply packedForms _ _ hi
  intro w hw
  unfold observed
  dsimp only
  split
  · unfold shift;split <;> omega
  · exact capBound _ _

end SignTwo

namespace SignTwo
open Finset

theorem xorBit (a b i : ℕ) : bit (a ^^^ b) i ≡ bit a i+bit b i [MOD 2] := by
  unfold bit
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem andBit (a b i : ℕ) : bit (a &&& b) i = bit a i*bit b i := by
  unfold bit
  rw [Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem bitSum (k n : ℕ) (f g : ℕ → ℕ)
    (h : ∀ i<n, bit (f i) k ≡ g i [MOD 2]) :
    bit (foldX n f) k ≡ ∑ i ∈ range n, g i [MOD 2] := by
  induction n with
  | zero => simp [foldX,bit,Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ]
    change bit (foldX n f ^^^ f n) k ≡ _ [MOD 2]
    exact (xorBit _ _ _).trans ((ih (fun i hi => h i (by omega))).add (h n (by omega)))

theorem column {k i : ℕ} (hk : k<180) (hi : i<48) (I U : ℕ → ℕ)
    (e : digit (fullTable.getD k 0) i = 8*(I i%2)+U i) (lo : U i<8) :
    bit (ep.getD i 0) k ≡ U i/2 [MOD 2] ∧
    bit (om.getD i 0) k ≡ (U i+1)/4 [MOD 2] ∧
    bit (va.getD i 0) k ≡ I i [MOD 2] := by
  obtain ⟨a,b,c⟩ := transpose k (List.mem_range.mpr hk) i (List.mem_range.mpr hi)
  rw [e] at a b c
  refine ⟨?_,?_,?_⟩ <;> unfold Nat.ModEq <;> omega

end SignTwo

namespace SignTwo

def decode (d r : ℕ) := reverseIndex.getD (d/2) 0 / 2^(8*r) % 256
def atX (a : ℕ) := 4*F (8*a)%32768/128
def atY (b d : ℕ) := F (8*b+d)%32768/128
def ends := [1,3,5,7]
set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem graph : ∀ d ∈ ends, ∀ b ∈ List.range 256, decode d (atY b d)=b := by
  decide +kernel

def ready (x y : ℕ) : Prop :=
  low x y ∈ rawList ∧
  (digit (low x y) 18=0 → (4*(x:ℤ)-y+9)%256=0) ∧
  (digit (low x y) 19=0 → (4*(x:ℤ)-y-9)%256=0)

instance (x y : ℕ) : Decidable (ready x y) := by unfold ready;infer_instance

def audit (d : ℕ) : Prop := ∀ a ∈ List.range 256, a%16 ≠ 0 →
    ready (8*a) (8*decode d (atX a)+d)
instance (d : ℕ) : Decidable (audit d) := by unfold audit;infer_instance

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem first : audit 1 := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem third : audit 3 := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem fifth : audit 5 := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem seventh : audit 7 := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem allLow : ∀ d ∈ ends, audit d := by
  intro d hd
  simp [ends] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact first
  · exact third
  · exact fifth
  · exact seventh

def centers : List ℤ := [-3,-1,1,3]
def coeff (d : ℤ) : ℕ := if d=1 ∨ d= -1 then 29 else 19
def hiGood (a b s : ℕ) (d : ℤ) : Prop :=
  high a b s d ∈ rawList ∧ ∀ i ∈ List.range 48, digit (high a b s d) i≠0
instance (a b s : ℕ) (d : ℤ) : Decidable (hiGood a b s d) := by unfold hiGood;infer_instance

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem allHigh : ∀ d ∈ centers, ∀ a ∈ List.range 32, a%2=1 →
    ∀ s ∈ List.range 2, hiGood a (coeff d*a%32) s d := by decide +kernel

end SignTwo

namespace SignTwo

def Valid (X Y R : ℕ) : Prop :=
  R ∈ rawList ∧
  (∀ i<48, digit R i≠0 → digit R i=atom ((row X Y).getD i 1)) ∧
  (∀ i, (i=18 ∨ i=19) → digit R i=0 →
     atom ((row X Y).getD i 1)=16-atom ((row X Y).getD (i+25) 1))

theorem small {X Y : ℕ} (eq : F Y=4*F X) (dx : X%8=0) (oy : Y%2=1)
    (lo : X%128≠0) : ready (X%2048) (Y%2048) := by
  let a := X%2048/8
  let b := Y%2048/8
  let d := Y%8
  have ha : a<256 := by unfold a;omega
  have hb : b<256 := by unfold b;omega
  have hd : d∈ends := by simp [d,ends];omega
  have nz : a%16≠0 := by unfold a;omega
  have x : X%2048=8*a := by unfold a;omega
  have y : Y%2048=8*b+d := by unfold b d;omega
  have xx := lowCurve eq dx oy
  rw [x,y] at xx
  have e : atY b d=atX a := congrArg (fun u : ℕ => u/128) xx
  have u := graph d hd b (List.mem_range.mpr hb)
  rw [e] at u
  have v := allLow d hd a (List.mem_range.mpr ha) nz
  rw [x,y,←u]
  exact v

theorem joinUnits {a b : ℕ} (x : 0<a) (y : 0<b)
    (da : 256∣(a:ℤ)) (db : 256∣(b:ℤ))
    (caseEq : G (13+(4*(a:ℤ)-b))=4*G (-8+((a:ℤ)+b)) ∨
       G (13+(4*(-(a:ℤ))-(-(b:ℤ))))=4*G (-8+((-(a:ℤ))+(-(b:ℤ))))) :
    atom a=16-atom b := by
  obtain ⟨ea,oa⟩ := splitAt x
  obtain ⟨eb,ob⟩ := splitAt y
  have hu : (a:ℤ)=2^order a*(unit a:ℤ) := by exact_mod_cast ea.symm
  have hv : (b:ℤ)=2^order b*(unit b:ℤ) := by exact_mod_cast eb.symm
  unfold atom
  rcases caseEq with c|c
  · obtain ⟨f,t⟩ := coupled da db c hu hv (by omega) (by omega)
    omega
  · have u : -(a:ℤ)=2^order a*(-(unit a:ℤ)) := by rw [hu,mul_neg]
    have v : -(b:ℤ)=2^order b*(-(unit b:ℤ)) := by rw [hv,mul_neg]
    obtain ⟨f,t⟩ := coupled (dvd_neg.mpr da) (dvd_neg.mpr db) c u v (by omega) (by omega)
    omega

theorem lowValid {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : F Y=4*F X) (dx : X%8=0) (oy : Y%2=1) (lo : X%128≠0) :
    Valid X Y (low (X%2048) (Y%2048)) := by
  obtain ⟨inside,up,dn⟩ := small eq dx oy lo
  have rem (i : ℕ) (hi : i<48) :
      digit (low (X%2048) (Y%2048)) i=cap 11 ((row X Y).getD i 1) := by
    rw [lowDigit _ _ hi,evaluate gap le hi]
    apply capEq
    have x : ((X%2048:ℕ):ℤ) ≡ X [ZMOD (2:ℤ)^11] := by unfold Int.ModEq;omega
    have y : ((Y%2048:ℕ):ℤ) ≡ Y [ZMOD (2:ℤ)^11] := by unfold Int.ModEq;omega
    exact ((x.mul_left _).add (y.mul_left _)).add_right _
  refine ⟨inside,?_,?_⟩
  · intro i hi h
    rw [rem i hi] at h ⊢
    exact capSound (rowPos gap le i) le_rfl h
  intro i chi hole
  have h := hole
  rw [rem i (by omega)] at h
  have d := capZeros (rowPos gap le i) h
  have a : 256∣(((row X Y).getD i 1):ℤ) := by exact_mod_cast d
  have b := evaluate (i:=i+25) gap le (by omega)
  have c := evaluate (i:=i) gap le (by omega)
  have u := curve eq
  apply joinUnits (rowPos gap le i) (rowPos gap le (i+25)) a
  · rw [b,Int.dvd_iff_emod_eq_zero]
    rcases chi with rfl|rfl
    · have v := up hole
      change (4*(X:ℤ) + (-1)*(Y:ℤ)+9)%256=0
      omega
    · have v := dn hole
      change (4*(X:ℤ) + (-1)*(Y:ℤ)+ -9)%256=0
      omega
  · rw [b,c]
    rcases chi with rfl|rfl
    · left
      change G (13+(4*(1*(X:ℤ)+1*(Y:ℤ)+ -1)-(4*(X:ℤ)+(-1)*(Y:ℤ)+9))) =
         4*G (-8+(1*(X:ℤ)+1*(Y:ℤ)+ -1+(4*(X:ℤ)+(-1)*(Y:ℤ)+9)))
      have t := onCurve u
      dsimp only at t
      simp only [one_mul,neg_one_mul,sub_eq_add_neg] at t ⊢
      exact t
    · right
      change G (13+(4*(-(1*(X:ℤ)+1*(Y:ℤ)+1))-(-(4*(X:ℤ)+(-1)*(Y:ℤ)+ -9)))) =
         4*G (-8+((-(1*(X:ℤ)+1*(Y:ℤ)+1))+(-(4*(X:ℤ)+(-1)*(Y:ℤ)+ -9))))
      have t := negative u
      dsimp only at t
      simp only [one_mul,neg_one_mul,sub_eq_add_neg] at t ⊢
      exact t

end SignTwo

namespace SignTwo
open Finset

theorem highForm {X Y a b r N : ℕ} {d : ℤ} (w : Form)
    (hr : 7≤r) (hx : X=2^r*a) (hy : (Y:ℤ)=d+2^r*b) (hn : 0<N)
    (form : (N:ℤ)=expr X Y w)
    (ok : observed (a%32) (b%32) (r%2) d w ≠ 0) :
    observed (a%32) (b%32) (r%2) d w=atom N := by
  let V : ℤ := w.1*a+w.2.1*b
  let C : ℤ := w.2.1*d+w.2.2
  have x : (X:ℤ)=(2:ℤ)^r*a := by exact_mod_cast hx
  have e : (N:ℤ)=2^r*V+C := by rw [form,expr,x,hy];unfold V C;ring
  unfold observed at ok ⊢
  dsimp only at ok ⊢
  by_cases z : C=0
  · rw [if_pos z] at ok ⊢
    rw [z,add_zero] at e
    have pv : 0<V := pos_of_mul_pos_right (e ▸ (by exact_mod_cast hn : (0:ℤ)<N))
      (by positivity : (0:ℤ)≤2^r)
    let v := V.toNat
    have vv : (v:ℤ)=V := Int.toNat_of_nonneg pv.le
    have vn : 0<v := by unfold v;omega
    have ev : N=2^r*v := by rw [←vv] at e;exact_mod_cast e
    have ca : ((a%32:ℕ):ℤ) ≡ a [ZMOD (2:ℤ)^5] := by unfold Int.ModEq;omega
    have cb : ((b%32:ℕ):ℤ) ≡ b [ZMOD (2:ℤ)^5] := by unfold Int.ModEq;omega
    have h : w.1*((a%32:ℕ):ℤ)+w.2.1*((b%32:ℕ):ℤ) ≡ v [ZMOD (2:ℤ)^5] := by
      rw [vv];exact (ca.mul_left _).add (cb.mul_left _)
    rw [capEq h] at ok ⊢
    have nv : cap 5 v≠0 := by intro bad;rw [shift,if_pos bad] at ok;exact ok rfl
    rw [shift,if_neg nv,capSound vn (by decide) nv,ev,atomMul vn]
  · rw [if_neg z] at ok ⊢
    have t : C ≡ (N:ℤ) [ZMOD (2:ℤ)^7] := by
      rw [e,Int.modEq_iff_dvd,add_sub_cancel_right]
      exact (pow_dvd_pow (2:ℤ) hr).trans (dvd_mul_right _ _)
    rw [capEq t] at ok ⊢
    exact capSound hn (by decide) ok

theorem highValid {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X) (eq : F Y=4*F X)
    (px : 0<X) (dx : X%128=0) (oy : Y%2=1) : ∃ R, Valid X Y R := by
  obtain ⟨r,a,b,d,hr,oa,hd,hx,hy,link⟩ := large eq px dx oy
  have e : b%32=coeff d*(a%32)%32 := by
    change b%32=multiplier d*(a%32)%32
    rw [Nat.mul_mod_mod,link]
  have g := allHigh d hd (a%32) (List.mem_range.mpr (by omega)) (by omega) (r%2)
    (List.mem_range.mpr (by omega))
  rw [←e] at g
  obtain ⟨mem,known⟩ := g
  refine ⟨_,mem,?_,?_⟩
  · intro i hi ok
    rw [highDigit _ _ _ _ hi] at ok ⊢
    exact highForm _ hr hx hy (rowPos gap le i) (evaluate gap le hi) ok
  · intro i h bad
    exact (known i (List.mem_range.mpr (by omega)) bad).elim

theorem dyadicCases {n m : ℕ} (gap : n+7≤ m) (eq : F (m+4)=4*F (n+4))
    (M : order (lcmInterval n 7)=order (lcmInterval m 7)) :
    ∃ R, Valid (n+4) (m+4) R := by
  obtain ⟨x,y⟩ := branches eq M
  have bound := limit (m:=m) (n:=n) eq
  by_cases dx : (n+4)%128=0
  · exact highValid (by omega) (by omega) eq (by omega) dx y
  · exact ⟨_,lowValid (by omega) (by omega) eq x y dx⟩

end SignTwo

/- Extend the verified dyadic computation to all four masks of the sign reduction. -/
namespace SignTwo
open Finset
def pairs4 : List (ℕ × ℕ) := [(0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,0),
    (0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400,1),
    (0xc600306018080009c013cd84111e47579c000002625500000000000002004b41108038643fa000907d2cc01008402c1000414e1400200872c00024810000000000000000002000c43700230124001681c002241040c0c02408290b84140ae2c20130400920009902228be028b4105c0124a8d00e101e049d091630d64b81c023025850f1760800,1),
    (0x8002e12c1400800a801eaa00000000000000004060b140000209071400000000000848000e000842000b00008038748d5200b1711aa0000000000004403f70002801f7a0008103cc002181324000c4372000c4370222406c049780b00f0cc000c0c02408214104102840820010410010000001028983148c0441c113389036881b00cb2036319180807e0212f9712c52c000,0)]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem masks4 : ∀ t ∈ pairs4, bitsOf t.1 = (2^180-1)*t.2 := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem maskBits4 : ∀ t ∈ pairs4, ∀ i ∈ List.range 180, bit ((2^180-1)*t.2) i = t.2 := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem coded4 {k : ℕ} (I U : ℕ → ℕ) (hk : k<180)
    (e : ∀ i<48, digit (fullTable.getD k 0) i = 8*(I i%2)+U i)
    (lo : ∀ i<48, U i<8) :
    ∀ t ∈ pairs4, (∑ i ∈ range 48, ∑ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j)
      then U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0)%2=t.2 := by
  intro t ht
  have h : bit (bitsOf t.1) k ≡ (∑ i ∈ range 48, ∑ j ∈ range (i+1),
      if t.1.testBit (i*(i+1)/2+j)
      then U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0) [MOD 2] := by
    unfold bitsOf
    refine bitSum _ _ _ _ (fun i hi => bitSum _ _ _ _ (fun j hj => ?_))
    have hy : j<48 := by omega
    obtain ⟨x,v,r⟩ := column hk hi I U (e i hi) (lo i hi)
    obtain ⟨y,w,s⟩ := column hk hy I U (e j hy) (lo j hy)
    split
    · refine (xorBit _ _ _).trans (((xorBit _ _ _).trans ?_).add ?_)
      · rw [andBit,andBit]
        exact (x.mul y).add (v.mul s)
      · rw [andBit]
        exact w.mul r
    · simp [bit,Nat.ModEq]
  have small : t.2<2 := (by decide +kernel : ∀ t ∈ pairs4, t.2<2) t ht
  rw [masks4 t ht,maskBits4 t ht k (List.mem_range.mpr hk)] at h
  unfold Nat.ModEq at h
  exact h.symm.trans (Nat.mod_eq_of_lt small)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem interpreted4 (I U : ℕ → ℕ) (R j W : ℕ) (row : (R,j,W) ∈ rawTable)
    (lo : ∀ i<48, U i<8) (od : ∀ i<48, U i%2=1)
    (known : ∀ i<48, digit R i ≠ 0 → digit R i=8*(I i%2)+U i)
    (link : ∀ i, (i=18 ∨ i=19) → digit R i=0 →
      8*(I i%2)+U i = 16-(8*(I (i+25)%2)+U (i+25))) :
    ∀ t ∈ pairs4, (∑ i ∈ range 48, ∑ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j)
      then U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0)%2=t.2 := by
  obtain ⟨bound,uniq,go⟩ := complete (R,j,W) row
  change j<48 at bound
  let z := if j=0 then 1 else 8*(I j%2)+U j
  have ok : z ∈ options j := by
    have a := lo j bound
    have b := od j bound
    simp [options,z];split_ifs <;> simp <;> omega
  obtain ⟨hk,e⟩ := go z ok
  have fillEq (i : ℕ) (hi : i<48) (h : ¬(i=18 ∨ i=19)) : fill R z i=8*(I i%2)+U i := by
    unfold fill
    split
    next eq =>
      have q : i=18 ∨ i=19 ∨ (i=j ∧ i≠0) := uniq i (List.mem_range.mpr hi) eq
      have r : i=j := by omega
      have nz : j≠0 := by omega
      rw [r];simp [z,nz]
    next ne => exact known i hi ne
  refine coded4 (k:=slot W z) I U hk ?_ lo
  intro i hi
  have w : digit (fullTable.getD (slot W z) 0) i = resolved R z i := e i (List.mem_range.mpr hi)
  rw [w,resolved]
  split
  next f => rw [fillEq _ (by omega) (by omega)];exact (link _ f.1 f.2).symm
  next f =>
    by_cases v : i=18 ∨ i=19
    · have b : digit R i ≠ 0 := fun q => f ⟨v,q⟩
      rw [fill,if_neg b,known _ hi b]
    · exact fillEq _ hi v


def Four : Prop :=
  let data := pairs4
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, n+7 ≤ m → F (m+4) = 4*F (n+4) →
  (lcmInterval n 7).factorization 2 = (lcmInterval m 7).factorization 2 →
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  ∃ I U : ℕ → ℕ, (∀ i<48, U i<8 ∧ Odd (U i) ∧ ∃ a : ℕ,
      L.getD i 1=2^(I i)*(U i+8*a)) ∧
    ∀ t ∈ data, (∑ i ∈ range 48, ∑ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j)
      then U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0)%2=t.2

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem dyadicFour : Four := by
  intro n m gap eq M
  let X := n+4
  let Y := m+4
  let L := row X Y
  have lim := limit (n:=n) (m:=m) eq
  have pos (i : ℕ) : 0<L.getD i 1 := rowPos (by unfold X Y;omega) (by unfold X Y;omega) i
  let I := fun i => order (L.getD i 1)
  let U := fun i => unit (L.getD i 1)%8
  have lo (i : ℕ) (_ : i<48) : U i<8 := Nat.mod_lt _ (by decide)
  have od (i : ℕ) (_ : i<48) : U i%2=1 := by
    have a := (splitAt (pos i)).2
    unfold U;omega
  obtain ⟨R,mem,known,link⟩ := dyadicCases gap eq M
  obtain ⟨⟨w,j,v⟩,a,rfl⟩ := List.mem_map.mp mem
  refine ⟨I,U,?_,interpreted4 I U w j v a lo od known link⟩
  intro i hi
  refine ⟨lo i hi,Nat.odd_iff.mpr (od i hi),unit (L.getD i 1)/8,?_⟩
  change L.getD i 1=2^(I i)*(U i+8*(unit (L.getD i 1)/8))
  unfold U
  rw [Nat.mod_add_div]
  exact (splitAt (pos i)).1.symm


end SignTwo

/- The open step asks for the first two masks. Use the stronger result
   for all four masks in the sign reduction. -/
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1.H3 := by
  intro n m gap eq M
  obtain ⟨I,U,ok,all⟩ := SignTwo.dyadicFour n m gap eq M
  have sub :
    let data : List (ℕ × ℕ) := [(0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,0),
      (0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400,1)]
    ∀ t ∈ data, t ∈ SignTwo.pairs4 := by decide +kernel
  exact ⟨I,U,ok,fun t ht => all t (sub t ht)⟩
