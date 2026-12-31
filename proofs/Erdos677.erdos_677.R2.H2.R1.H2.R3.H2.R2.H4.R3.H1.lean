import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3

-- Credit: @KoukiHama
/-!
Unconditional arithmetic for the ratio-four case of seven-term lcm equality.
The centers satisfy the dyadic constraints and belong to 13800 candidate
classes. The implication using OddLaw does not prove OddLaw. That property
is the companion reciprocity goal in the parent reduction.

The theorem centers counts candidate center pairs before and after the
symbol test, using injectivity of CRT reconstruction. The theorem charts
counts primitive residue directions. Theorem distinct checks that the
498 indices are projectively distinct, and determinant handles points
with the same index. The theorem full is the link back to lcm equality.
It places every admissible pair, under OddLaw, in this explicit sieve.

For the folded ratio see T. Julsgaard, Lemma 10.3 of
https://aixiv.online/pdf/2612.03214v1. The supplementary grid calculation at
https://github.com/T-Julsgaard/Erdos677/blob/a81ae3e2cba9c05200dad6be2e576f235a57fd03/src/verification/supplementary/verify_677_length_seven_edge_reciprocity.py
motivates the comparison. The extra tags are treated as data throughout.
No numerical answer from a separate program is used as a proof here.
-/
namespace SievePoly
def F (x : ℕ) := x*(x^2-1)*(x^2-4)*(x^2-9)
end SievePoly

/-!
# The three local tables for ratio four at moduli 16, 9, 25

The product/lcm periodicity argument below is adapted from the transfer lemma
in PR 409960 and from @aptimass (see the original attribution below).
Every tag in the table is a label. No reciprocity law is assumed in 'local_rows'.
-/
namespace RatioFour
open Finset

abbrev Row := ℕ × ℕ × ℕ
abbrev Key := ℕ × ℕ
def key (z : Row) : Key := (z.1,z.2.1)
def label (z : Row) := z.2.2
def xy (n m r : ℕ) : Key := ((n+4)%r,(m+4)%r)

-- TABLES
def T2 : List Row := [
  (0,1,6),(0,3,6),(0,13,6),(0,15,6),(8,5,6),(8,7,6),
  (8,9,6),(8,11,6)]

def T3 : List Row := [
  (0,0,11),(0,3,11),(0,6,11),(1,1,12),(1,2,13),(1,7,11),
  (1,8,15),(2,1,9),(2,2,12),(2,7,15),(2,8,15),(3,0,11),
  (3,3,11),(3,6,11),(6,0,11),(6,3,11),(6,6,11),(7,1,15),
  (7,2,15),(7,7,8),(7,8,13),(8,1,15),(8,2,11),(8,7,9),
  (8,8,8)]

def T5 : List Row := [
  (0,0,13),(0,1,12),(0,24,12),(1,0,12),(1,1,1),(1,24,0),
  (2,2,6),(2,3,9),(2,22,5),(2,23,4),(3,2,9),(3,3,2),
  (3,22,4),(3,23,5),(4,15,12),(4,19,1),(4,21,0),(5,9,12),
  (5,11,12),(5,20,13),(6,15,12),(6,19,0),(6,21,1),(7,8,4),
  (7,18,9),(8,7,4),(8,17,9),(9,5,12),(9,14,1),(9,16,0),
  (10,15,13),(10,19,12),(10,21,12),(11,5,12),(11,14,0),(11,16,1),
  (14,9,1),(14,11,0),(14,20,12),(15,4,12),(15,6,12),(15,10,13),
  (16,9,0),(16,11,1),(16,20,12),(17,8,9),(17,18,4),(18,7,9),
  (18,17,4),(19,4,1),(19,6,0),(19,10,12),(20,5,13),(20,14,12),
  (20,16,12),(21,4,0),(21,6,1),(21,10,12),(22,2,5),(22,3,4),
  (22,22,6),(22,23,9),(23,2,4),(23,3,5),(23,22,9),(23,23,2),
  (24,0,12),(24,1,0),(24,24,1)]

-- Credit: @aptimass for the interval identity.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/af620f069572d6b558430390b9fd5fd93a7d2f9c/reductions/Erdos677.erdos_677.R3.lean#L31-L38 (via LTS Wiki)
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

private theorem mod_prod (n j d : ℕ) : prod7 n j % d = prod7 (n%d) j % d := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [prod_step,prod_step,Nat.mul_mod,Nat.mul_mod (prod7 (n%d) j),ih,
        Nat.add_assoc n,Nat.add_assoc (n%d),Nat.mod_add_mod]

private theorem three_nonroot {n : ℕ} (h : n%9 < 2) :
    prod7 n 7 % 81 = 18 ∨ prod7 n 7 % 81 = 63 := by
  have tab : ∀ i : Fin 81, i.val%9 < 2 → prod7 i.val 7 % 81 = 18 ∨
      prod7 i.val 7 % 81 = 63 := by decide +kernel
  rw [mod_prod]
  apply tab ⟨n%81,Nat.mod_lt _ (by decide)⟩
  change (n%81)%9 < 2
  rw [Nat.mod_mod_of_dvd n (by decide : 9 ∣ 81)]
  exact h

set_option maxRecDepth 3200 in
set_option maxHeartbeats 2000000 in
private theorem five_critical {n : ℕ} (h : n%25 = 8 ∨ n%25 = 9) :
    prod7 n 7 % 625 = 525 ∨ prod7 n 7 % 625 = 100 := by
  have tab : ∀ i : Fin 625, (i.val%25 = 8 ∨ i.val%25 = 9) →
      prod7 i.val 7 % 625 = 525 ∨ prod7 i.val 7 % 625 = 100 := by decide +kernel
  rw [mod_prod]
  apply tab ⟨n%625,Nat.mod_lt _ (by decide)⟩
  change (n%625)%25 = 8 ∨ (n%625)%25 = 9
  rw [Nat.mod_mod_of_dvd n (by decide : 25 ∣ 625)]
  exact h

def mod5target (n : ℕ) : ℕ :=
  if (n+4)%5=2 ∨ (n+4)%5=3 then 125 else 25

private theorem mod5_prod (n : ℕ) :
    prod7 n 7 % mod5target (n%25) = prod7 (n%25) 7 % mod5target (n%25) := by
  have r : ∀ i : Fin 125, prod7 i.val 7 % mod5target (i.val%25) =
      prod7 (i.val%25) 7 % mod5target (i.val%25) := by decide +kernel
  have u := r ⟨n%125,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd n (show 25 ∣ 125 by decide)] at u
  have k : mod5target (n%25) ∣ 125 := by
    unfold mod5target
    split <;> decide
  exact (show prod7 n 7 % mod5target (n%25) = prod7 (n%125) 7 % mod5target (n%25) from by
    rw [← Nat.mod_mod_of_dvd (prod7 n 7) k,mod_prod,
      Nat.mod_mod_of_dvd (prod7 (n%125) 7) k]).trans u

def Bits (k e n : ℕ) := Nat.gcd k (e*excess n 7)
def Cap (p n : ℕ) := Nat.gcd p (interval n 7)

set_option maxHeartbeats 3000000 in
private theorem lookup (n : ℕ) :
    Bits 32 1 n = Bits 32 1 (n%16) ∧ Bits 32 4 n = Bits 32 4 (n%16) ∧
    Bits 27 1 n = Bits 27 1 (n%9) ∧ Bits 27 4 n = Bits 27 4 (n%9) ∧
    Bits 5 1 n = Bits 5 1 (n%5) ∧ Bits 5 4 n = Bits 5 4 (n%5) := by
  have t : ∀ i : Fin 60,
      Bits 32 1 i.val = Bits 32 1 (i.val%4) ∧ Bits 32 4 i.val = Bits 32 4 (i.val%4) ∧
      Bits 27 1 i.val = Bits 27 1 (i.val%3) ∧ Bits 27 4 i.val = Bits 27 4 (i.val%3) ∧
      Bits 5 1 i.val = Bits 5 1 (i.val%5) ∧ Bits 5 4 i.val = Bits 5 4 (i.val%5) := by decide +kernel
  have S (m : ℕ) :
      Bits 32 1 m = Bits 32 1 (m%4) ∧ Bits 32 4 m = Bits 32 4 (m%4) ∧
      Bits 27 1 m = Bits 27 1 (m%3) ∧ Bits 27 4 m = Bits 27 4 (m%3) ∧
      Bits 5 1 m = Bits 5 1 (m%5) ∧ Bits 5 4 m = Bits 5 4 (m%5) := by
    have h := t ⟨m%60,Nat.mod_lt _ (by decide)⟩
    simp only [Nat.mod_mod_of_dvd m (show 4 ∣ 60 by decide),
      Nat.mod_mod_of_dvd m (show 3 ∣ 60 by decide),Nat.mod_mod_of_dvd m (show 5 ∣ 60 by decide)] at h
    unfold Bits at h ⊢
    rw [per60 m 7 (by decide)]
    exact h
  obtain ⟨a,b,c,d,e,f⟩ := S n
  obtain ⟨a',b',_⟩ := S (n%16)
  obtain ⟨_,_,c',d',_⟩ := S (n%9)
  rw [Nat.mod_mod_of_dvd n (show 4 ∣ 16 by decide)] at a' b'
  rw [Nat.mod_mod_of_dvd n (show 3 ∣ 9 by decide)] at c' d'
  exact ⟨a.trans a'.symm,b.trans b'.symm,c.trans c'.symm,d.trans d'.symm,e,f⟩

def accepts (L : List Row) (n m d : ℕ) := xy n m d ∈ L.map key

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4500000 in
theorem local_rows {n m : ℕ}
    (lc : lcmInterval m 7 = lcmInterval n 7)
    (eq : SievePoly.F (m+4) = 4*SievePoly.F (n+4)) :
    accepts T2 n m 16 ∧ accepts T3 n m 9 ∧ accepts T5 n m 25 := by
  have E : interval m 7 = interval n 7 := (align m 7).symm.trans (lc.trans (align n 7))
  have M (p : ℕ) (hp : 0 < p) : Cap p (m%p) = Cap p (n%p) := by
    unfold Cap
    rw [← local_gcd p m 7 hp, ← local_gcd p n 7 hp, E]
  have P : prod7 m 7 = 4*prod7 n 7 := by
    rw [←prod_eq,←prod_eq]
    exact eq
  have B (r : ℕ) : Bits r 1 m = Bits r 4 n := by
    have h := P
    rw [product_excess,product_excess,E,←Nat.mul_assoc] at h
    unfold Bits
    rw [one_mul,Nat.eq_of_mul_eq_mul_right (posI _ _) h]
  have F2 : ∀ i j : Fin 16, Cap 16 j.val = Cap 16 i.val →
      Bits 32 1 j.val = Bits 32 4 i.val →
      xy i.val j.val 16 ∈ T2.map key := by decide +kernel
  have F3 : ∀ i j : Fin 9, Cap 9 j.val = Cap 9 i.val →
      Bits 27 1 j.val = Bits 27 4 i.val →
      (i.val < 2 → j.val < 2 → False) → xy i.val j.val 9 ∈ T3.map key := by decide +kernel
  have F5 : ∀ i j : Fin 25, Bits 5 1 (j.val%5) = Bits 5 4 (i.val%5) →
      mod5target i.val = mod5target j.val →
      prod7 j.val 7 % mod5target j.val = 4*(prod7 i.val 7 % mod5target i.val) % mod5target i.val →
      ((i.val = 8 ∨ i.val = 9) → (j.val = 8 ∨ j.val = 9) → False) →
      xy i.val j.val 25 ∈ T5.map key := by decide +kernel
  have conflict (hn : n%9 < 2) (hm : m%9 < 2) : False := by
    have h := three_nonroot hm
    rw [P,Nat.mul_mod] at h
    rcases three_nonroot hn with hh|hh <;> rw [hh] at h <;> revert h <;> decide
  have crit (hn : n%25 = 8 ∨ n%25 = 9) (hm : m%25 = 8 ∨ m%25 = 9) : False := by
    have h := five_critical hm
    rw [P,Nat.mul_mod] at h
    rcases five_critical hn with hh|hh <;> rw [hh] at h <;> revert h <;> decide
  have redeq (r : ℕ) : xy n m r = xy (n%r) (m%r) r := by
    unfold xy
    rw [Nat.mod_add_mod,Nat.mod_add_mod]
  obtain ⟨u,_,v,_,w,_⟩ := lookup m
  obtain ⟨_,u',_,v',_,w'⟩ := lookup n
  have W : Bits 5 1 (m%25%5) = Bits 5 4 (n%25%5) := by
    rw [Nat.mod_mod_of_dvd m (by decide : 5 ∣ 25),Nat.mod_mod_of_dvd n (by decide : 5 ∣ 25)]
    exact w.symm.trans ((B 5).trans w')
  have modEq : mod5target (n%25) = mod5target (m%25) :=
    (by decide +kernel : ∀ i j : Fin 25, Bits 5 1 (j.val%5) = Bits 5 4 (i.val%5) →
      mod5target i.val = mod5target j.val) ⟨n%25,by omega⟩ ⟨m%25,by omega⟩ W
  have P5 : prod7 (m%25) 7 % mod5target (m%25) =
        4*(prod7 (n%25) 7 % mod5target (n%25)) % mod5target (n%25) := by
    rw [←mod5_prod,←mod5_prod,←modEq,P,Nat.mul_mod_mod]
  unfold accepts
  rw [redeq 16,redeq 9,redeq 25]
  exact ⟨F2 ⟨n%16,by omega⟩ ⟨m%16,by omega⟩ (M 16 (by decide)) (u.symm.trans ((B 32).trans u')),
    F3 ⟨n%9,by omega⟩ ⟨m%9,by omega⟩ (M 9 (by decide)) (v.symm.trans ((B 27).trans v')) conflict,
    F5 ⟨n%25,by omega⟩ ⟨m%25,by omega⟩ W modEq P5 crit⟩

end RatioFour

/-!
# Cardinalities of the ratio-four congruence sieve

'necessary' uses the product equation and the common lcm. 'after_parity'
additionally requires the four Hilbert product bits to cancel. The latter
input is the open companion problem on cancellation.
-/
namespace RatioFour
open Finset

abbrev Triple := Row × Row × Row
def rows : Finset Triple := T2.toFinset ×ˢ T3.toFinset ×ˢ T5.toFinset

theorem mem {z : Triple} : z ∈ rows ↔ z.1 ∈ T2 ∧ z.2.1 ∈ T3 ∧ z.2.2 ∈ T5 := by
  simp [rows]

def mix (a b c : ℕ) := (225*a + 2800*b + 576*c) % 3600
def restore (z : Triple) : Key :=
  (mix z.1.1 z.2.1.1 z.2.2.1, mix z.1.2.1 z.2.1.2.1 z.2.2.2.1)

def proj (k : Key) (r : ℕ) : Key := (k.1%r,k.2%r)
def ids (x y z : Key) : Key := (mix x.1 y.1 z.1,mix x.2 y.2 z.2)

theorem split16 (a b c : ℕ) : mix a b c % 16 = a % 16 := by
  unfold mix
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 3600)]
  omega

theorem split9 (a b c : ℕ) : mix a b c % 9 = b % 9 := by
  unfold mix
  rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 3600)]
  omega

theorem split25 (a b c : ℕ) : mix a b c % 25 = c % 25 := by
  unfold mix
  rw [Nat.mod_mod_of_dvd _ (by decide : 25 ∣ 3600)]
  omega

theorem collect (n : ℕ) : mix (n%16) (n%9) (n%25) = n%3600 := by
  have aux : 225*(n%16) + 2800*(n%9) + 576*(n%25) + 3600*((n/16)+7*(n/9)+4*(n/25))
      = n + 3600*n := by omega
  have h := congrArg (fun a : ℕ => a%3600) aux
  simp only [Nat.add_mul_mod_self_left] at h
  exact h

def Well (L : List Row) (d : ℕ) :=
  (∀ z ∈ L, proj (key z) d = key z) ∧
  (∀ z ∈ L, ∀ w ∈ L, key z = key w → z=w)

set_option maxHeartbeats 2000000 in
theorem inputs : Well T2 16 ∧ Well T3 9 ∧ Well T5 25 := by
  unfold Well
  decide +kernel

theorem split {z : Triple} (h : z ∈ rows) :
    proj (restore z) 16 = key z.1 ∧ proj (restore z) 9 = key z.2.1 ∧
    proj (restore z) 25 = key z.2.2 := by
  obtain ⟨a,b,c⟩ := mem.mp h
  obtain ⟨i,j,k⟩ := inputs
  have u := i.1 _ a
  have v := j.1 _ b
  have w := k.1 _ c
  simp only [proj,restore,split16,split9,split25]
  exact ⟨u,v,w⟩

theorem unique : Set.InjOn restore ↑rows := by
  intro z hz w hw he
  obtain ⟨a,b,c⟩ := split hz
  obtain ⟨u,v,t⟩ := split hw
  rw [he] at a b c
  obtain ⟨i,j,k⟩ := inputs
  obtain ⟨l,m,n⟩ := mem.mp hz
  obtain ⟨p,q,r⟩ := mem.mp hw
  exact Prod.ext (i.2 _ l _ p (a.symm.trans u))
    (Prod.ext (j.2 _ m _ q (b.symm.trans v)) (k.2 _ n _ r (c.symm.trans t)))

def possible := rows.image restore
def checksum (z : Triple) := Nat.xor (label z.1) (Nat.xor (label z.2.1) (label z.2.2))
def passes := rows.filter fun z => checksum z = 4
def remaining := passes.image restore

theorem witness {n m : ℕ}
    (lc : lcmInterval m 7 = lcmInterval n 7)
    (eq : SievePoly.F (m+4) = 4*SievePoly.F (n+4)) :
    ∃ z ∈ rows, restore z = xy n m 3600 := by
  obtain ⟨u,v,w⟩ := local_rows lc eq
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp u
  obtain ⟨b,hb,eb⟩ := List.mem_map.mp v
  obtain ⟨c,hc,ec⟩ := List.mem_map.mp w
  refine ⟨(a,b,c),mem.mpr ⟨ha,hb,hc⟩,?_⟩
  change ids (key a) (key b) (key c) = _
  rw [ea,eb,ec]
  simp only [ids,xy,collect]

theorem necessary {n m : ℕ}
    (lc : lcmInterval m 7 = lcmInterval n 7)
    (eq : SievePoly.F (m+4) = 4*SievePoly.F (n+4)) :
    xy n m 3600 ∈ possible ∧ possible.card = 13800 := by
  refine ⟨mem_image.mpr (witness lc eq),?_⟩
  rw [possible,card_image_of_injOn unique,rows,card_product,card_product]
  decide +kernel

def Cancellation (n m : ℕ) : Prop :=
  ∀ z ∈ rows, key z.1 = xy n m 16 → key z.2.1 = xy n m 9 →
    key z.2.2 = xy n m 25 → checksum z = 4

set_option maxRecDepth 45000 in
set_option maxHeartbeats 7500000 in
theorem passes_count : passes.card = 944 := by decide +kernel

theorem pass_card : remaining.card = 944 := by
  have h : Set.InjOn restore ↑passes :=
    fun _ ha _ hb => unique (mem_filter.mp ha).1 (mem_filter.mp hb).1
  rw [remaining,card_image_of_injOn h]
  exact passes_count

theorem after_parity {n m : ℕ}
    (lc : lcmInterval m 7 = lcmInterval n 7)
    (eq : SievePoly.F (m+4) = 4*SievePoly.F (n+4)) (law : Cancellation n m) :
    xy n m 3600 ∈ remaining ∧ remaining.card = 944 ∧ (possible \ remaining).card = 12856 := by
  obtain ⟨z,hz,he⟩ := witness lc eq
  obtain ⟨a,b,c⟩ := split hz
  rw [he] at a b c
  have h := law z hz
  simp only [proj,xy,Nat.mod_mod_of_dvd _ (show 16 ∣ 3600 by decide),
    Nat.mod_mod_of_dvd _ (show 9 ∣ 3600 by decide),Nat.mod_mod_of_dvd _ (show 25 ∣ 3600 by decide)] at a b c
  have sub : remaining ⊆ possible := Finset.image_mono restore (filter_subset _ rows)
  refine ⟨mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,h a.symm b.symm c.symm⟩,he⟩,pass_card,?_⟩
  rw [card_sdiff_of_subset sub,(necessary lc eq).2,pass_card]

end RatioFour

/-! Projection of folded ratios modulo small prime powers. -/
namespace SieveAux
def D3 (x : ℕ) := x*(x^2-1)*(x^2-9)

theorem project {Z W p q m k : ℕ} (pos : 0 < m) (h : Z*p = W*q)
    (r : W % m = (k*Z) % m) : p ≡ k*q [MOD m / Nat.gcd m Z] := by
  have s : W ≡ k*Z [MOD m] := r
  apply Nat.ModEq.cancel_left_div_gcd pos
  rw [h,Nat.mul_left_comm Z k,← Nat.mul_assoc]
  exact s.mul_right q

theorem one_unit {p q l : ℕ} (cop : Nat.gcd q p = 1) (big : 1 < l)
    (bad : p % l = 0) : q % l ≠ 0 := by
  intro h
  have d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero bad)
  rw [cop] at d
  exact Nat.ne_of_gt big (Nat.eq_one_of_dvd_one d)

theorem sq32 (n : ℕ) : n^2%32=(n%16)^2%32 := by
  have t : ∀ i : Fin 32, i.val^2%32=(i.val%16)^2%32 := by decide +kernel
  rw [Nat.pow_mod]
  have e := t ⟨n%32,Nat.mod_lt _ (by decide)⟩
  change (n%32)^2%32=(n%32%16)^2%32 at e
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)] at e
  exact e

theorem mix3 {a b p q : ℕ} (e : a*p=b*q)
    (ap : a%3=0) (hb : b%9=3 ∨ b%9=6) (hp : p%3=0) : q%3=0 := by
  have c : Nat.gcd 9 b=3 := by
    rw [Nat.gcd_rec]
    rcases hb with h|h <;> rw [h] <;> decide
  have t : 9 ∣ b*q := by
    rw [←e]
    obtain ⟨r,hr⟩ := Nat.dvd_of_mod_eq_zero ap
    obtain ⟨s,hs⟩ := Nat.dvd_of_mod_eq_zero hp
    exact ⟨r*s,by rw [hr,hs]; ring⟩
  have u : b*q ≡ b*0 [MOD 9] := by
    rw [Nat.mul_zero]
    exact Nat.mod_eq_zero_of_dvd t
  have l := Nat.ModEq.cancel_left_div_gcd (by decide : 0 < 9) u
  rw [c] at l
  exact l

theorem triple_eval {x : ℕ} (lo : 4 ≤ x) (r : x^2%9=4) :
    D3 x % 3 = 0 ∧ ((5*D3 x)%9=3 ∨ (5*D3 x)%9=6) := by
  have h : 16 ≤ x^2 := Nat.pow_le_pow_left lo 2
  have b : (x^2-1)%9=3 := by omega
  have d : (x^2-9)%9=4 := by omega
  have w : D3 x % 9 = (x%9*3%9*4)%9 := by
    unfold D3
    rw [Nat.mul_mod, Nat.mul_mod x, b,d]
  have t : ∀ i : Fin 9, i.val^2%9=4 →
      (i.val*3%9*4)%9 %3=0 ∧ ((5*((i.val*3%9*4)%9))%9=3 ∨ (5*((i.val*3%9*4)%9))%9=6) := by decide +kernel
  rw [Nat.pow_mod] at r
  have u := t ⟨x%9,Nat.mod_lt _ (by decide)⟩ r
  rw [←Nat.mod_mod_of_dvd (D3 x) (by decide : 3 ∣ 9),Nat.mul_mod 5,w]
  exact u

theorem adjust {p q Z W : ℕ} (h : Z*p=W*q) (z : Z%9=0) (w : W%9=6) :
    q%3=0 := by
  have t := project (k:=0) (by decide : 0<9) h.symm (by simpa using z)
  rw [Nat.gcd_rec,w,Nat.zero_mul] at t
  exact t

end SieveAux

/-! Two residue restrictions for the folded curve with ratio four.
The dyadic test needs no symbol calculations. -/
namespace RatioFour
open Finset

theorem heads {n m : ℕ}
    (lc : lcmInterval m 7 = lcmInterval n 7)
    (eq : SievePoly.F (m+4) = 4*SievePoly.F (n+4)) :
    (n+4)%8=0 ∧ (m+4)%2=1 ∧
      ((n+4)^2%128=(44*((m+4)^2%32+28)+4)%128 ∨
       (n+4)^2%128=(76*((m+4)^2%32+28)+4)%128) := by
  have r := (local_rows lc eq).1
  have t : ∀ z ∈ T2.map key, z.1%8=0 ∧ z.2%2=1 ∧
     (z.1^2%128=(44*(z.2^2%32+28)+4)%128 ∨
      z.1^2%128=(76*(z.2^2%32+28)+4)%128) := by decide +kernel
  have h : (n+4)%16%8=0 ∧ (m+4)%16%2=1 ∧
      (((n+4)%16)^2%128=(44*(((m+4)%16)^2%32+28)+4)%128 ∨
       ((n+4)%16)^2%128=(76*(((m+4)%16)^2%32+28)+4)%128) := t _ r
  rw [Nat.mod_mod_of_dvd _ (show 8 ∣ 16 by decide),
      Nat.mod_mod_of_dvd _ (show 2 ∣ 16 by decide), ←SieveAux.sq32] at h
  have g : (n+4)^2%128=((n+4)%16)^2%128 := by
    have u : ∀ i : Fin 128, i.val%8=0 →
        i.val^2%128=(i.val%16)^2%128 := by decide +kernel
    rw [Nat.pow_mod]
    have z := u ⟨(n+4)%128, Nat.mod_lt _ (by decide)⟩
    change (n+4)%128%8=0 → ((n+4)%128)^2%128=(((n+4)%128)%16)^2%128 at z
    rw [Nat.mod_mod_of_dvd _ (show 16 ∣ 128 by decide),
        Nat.mod_mod_of_dvd _ (show 8 ∣ 128 by decide)] at z
    exact z h.1
  rw [g]
  exact h

theorem dyadic {n m p q : ℕ}
    (lc : lcmInterval m 7 = lcmInterval n 7)
    (eq : SievePoly.F (m+4) = 4*SievePoly.F (n+4))
    (cross : ((n+4)^2-4)*p=((m+4)^2-4)*q) :
    q%128=(44*p)%128 ∨ q%128=(76*p)%128 := by
  obtain ⟨_,odd,step⟩ := heads lc eq
  have ns : 16 ≤ (n+4)^2 := Nat.pow_le_pow_left (Nat.le_add_left 4 n) 2
  have ms : 16 ≤ (m+4)^2 := Nat.pow_le_pow_left (Nat.le_add_left 4 m) 2
  have ee : Nat.gcd 128 ((m+4)^2-4) = 1 := by
    have hh : (m+4)^2%2=1 := by rw [Nat.pow_mod,odd]
    have t : ∀ i : Fin 128, i.val%2=1 → Nat.gcd i.val 128=1 := by decide +kernel
    rw [Nat.gcd_rec]
    apply t ⟨((m+4)^2-4)%128,by omega⟩
    change ((m+4)^2-4)%128%2=1
    omega
  rcases step with t|t
  · left
    have u := SieveAux.project (by decide : 0<128) (k:=44) cross.symm (by omega)
    rw [ee,Nat.div_one] at u
    exact u
  · right
    have u := SieveAux.project (by decide : 0<128) (k:=76) cross.symm (by omega)
    rw [ee,Nat.div_one] at u
    exact u

theorem simple32 {p q : ℕ} (r : q%128=(44*p)%128 ∨ q%128=(76*p)%128) :
    q ≡ 12*p [MOD 32] := by
  change q%32=(12*p)%32
  omega

end RatioFour

/-! Necessary conditions on the primitive direction of the folded ratio.
The use of the Hilbert symbol calculation is explicit in allowed. -/
namespace RatioFour
open Finset

def LowThree (x y : ℕ) : Prop :=
  (x^2%9=0 ∧ y^2%9=0) ∨ (x^2%9=1 ∧ y^2%9=4)

def HighThree (x y : ℕ) : Prop :=
  (x^2%9=1 ∨ x^2%9=4) ∧ (y^2%9=1 ∨ (x^2%9=4 ∧ y^2%9=4))

def SideFive (x y : ℕ) : Prop :=
  (x^2%25=4 ∧ y^2%25=9) ∨ (x^2%25=9 ∧ y^2%25=4) ∨
  ((x^2%25=14 ∨ x^2%25=24) ∧ (x+y)%25=0)

def Projected (x y : ℕ) : Prop :=
  (x+y)%5=0 ∧ (x%5=0 ∨ x%5=2 ∨ x%5=3) ∧
    ((LowThree x y ∧ SideFive x y) ∨ (HighThree x y ∧ x%5=0 ∧ (x+y)%25=0))

instance dProjected (x y : ℕ) : Decidable (Projected x y) := by
  unfold Projected LowThree HighThree SideFive
  infer_instance

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 52000 in
theorem projection : ∀ z ∈ passes, Projected (restore z).1 (restore z).2 := by
  decide +kernel

theorem allowed {n m : ℕ}
    (lc : lcmInterval m 7 = lcmInterval n 7)
    (eq : SievePoly.F (m+4) = 4*SievePoly.F (n+4)) (law : Cancellation n m) :
    Projected (n+4) (m+4) := by
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (after_parity lc eq law).1
  have h := projection z hz
  rw [he] at h
  have sq {d : ℕ} (hd : d ∣ 3600) (r : ℕ) :
      (r%3600)^2%d=r^2%d := by
    rw [Nat.pow_mod,Nat.mod_mod_of_dvd _ hd,←Nat.pow_mod]
  have plus {d : ℕ} (hd : d ∣ 3600) (x y : ℕ) :
      (x%3600+y%3600)%d=(x+y)%d := by
    rw [Nat.add_mod,Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd,←Nat.add_mod]
  simp only [Projected,LowThree,HighThree,SideFive,xy,Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 3600),
    sq (by decide : 9 ∣ 3600),sq (by decide : 25 ∣ 3600),
    plus (by decide : 5 ∣ 3600),plus (by decide : 25 ∣ 3600)] at h
  exact h

theorem code11 {x y p q : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) (h : LowThree x y)
    (e : (x^2-4)*p=(y^2-4)*q) :
    p%9=q%9 ∨ p%3=0 := by
  have u : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have v : 16 ≤ y^2 := Nat.pow_le_pow_left hy 2
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · have t := SieveAux.project (k:=1) (by decide : 0 < 9) e (by rw [Nat.one_mul];omega)
    rw [Nat.gcd_rec,show (x^2-4)%9=5 by omega,Nat.one_mul] at t
    exact Or.inl t
  · exact Or.inr (SieveAux.adjust e.symm (by omega) (by omega))

open SieveAux in
theorem code15 {x y p q g : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y)
    (h : HighThree x y) (eq : SievePoly.F y = 4*SievePoly.F x)
    (cop : Nat.gcd q p=1) (z : x^2-4 = g*q) (w : y^2-4 = g*p) : p%3≠0 := by
  intro bad
  apply one_unit cop (by decide : 1 < 3) bad
  have xs : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have ys : 16 ≤ y^2 := Nat.pow_le_pow_left hy 2
  have gp : 0 < g := Nat.pos_of_ne_zero (by intro e;rw [e,Nat.zero_mul] at z;omega)
  have ee : D3 y*p=(4*D3 x)*q := by
    apply Nat.eq_of_mul_eq_mul_left gp
    unfold D3
    calc
      _ = y*(y^2-1)*(g*p)*(y^2-9) := by ring
      _ = 4*(x*(x^2-1)*(g*q)*(x^2-9)) := by rw [←w,←z]; exact eq
      _ = _ := by ring
  obtain ⟨xx,yy⟩ := h
  rcases yy with lo|⟨a,b⟩
  · have cross : (x^2-4)*p = (y^2-4)*q := by rw [w,z];ring
    exact mix3 cross (by omega) (Or.inr (by omega)) bad
  · have t := (triple_eval hx a).2
    exact mix3 ee (triple_eval hy b).1 (by omega) bad

theorem code13 {x y p q : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y)
    (h : x%5=0) (t : (x+y)%25=0)
    (e : (x^2-4)*p=(y^2-4)*q) : p%125=q%125 := by
  have xs : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have ys : 16 ≤ y^2 := Nat.pow_le_pow_left hy 2
  have eq : x^2%125=y^2%125 := by
    obtain ⟨i,a⟩ := Nat.dvd_of_mod_eq_zero h
    obtain ⟨j,b⟩ := Nat.dvd_of_mod_eq_zero t
    have form : y^2+125*(2*i*j)=x^2+125*(5*j^2) := by
      have d : 2*x*(x+y) = 125*(2*i*j) := by rw [b,a]; ring
      rw [← d, show 125*(5*j^2)=(x+y)^2 by rw [b]; ring]
      ring
    have z := congrArg (fun m => m%125) form
    simpa only [Nat.add_mul_mod_self_left] using z.symm
  have k : Nat.gcd 125 (x^2-4)=1 := by
    have c : x^2%5=0 := by rw [Nat.pow_mod,h]
    have small : ∀ i : Fin 125, i.val%5=1 → Nat.gcd i.val 125=1 := by decide +kernel
    rw [Nat.gcd_rec]
    apply small ⟨(x^2-4)%125, by omega⟩
    change (x^2-4)%125%5=1
    omega
  have w := SieveAux.project (k:=1) (by decide : 0<125) e (by rw [Nat.one_mul];omega)
  rw [k,Nat.div_one,Nat.one_mul] at w
  exact w

end RatioFour

/-! The fifth-adic directions in the first of the two passing sign triples. -/
namespace RatioFour
open Finset

def poly (n : ℕ) := n*(n^2+624)*(n^2+621)*(n^2+616)

theorem mod625 {x : ℕ} (hx : 4 ≤ x) (r : x%5=2 ∨ x%5=3) :
    SievePoly.F x%625 = poly (x%125)%625 := by
  have big : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have h : (SievePoly.F x) ≡ poly x [MOD 625] := by
    have p (t : ℕ) (ht : t ≤ 9) : x^2-t ≡ x^2+(625-t) [MOD 625] := by
      change (x^2-t)%625=(x^2+(625-t))%625
      omega
    exact (((Nat.ModEq.refl x).mul (p 1 (by decide))).mul
      (p 4 (by decide))).mul (p 9 (by decide))
  have a : poly x ≡ poly (x%625) [MOD 625] := by
    have t : x ≡ x%625 [MOD 625] := (Nat.mod_modEq _ _).symm
    exact ((t.mul ((t.pow 2).add_right 624)).mul
      ((t.pow 2).add_right 621)).mul ((t.pow 2).add_right 616)
  have tab : ∀ i : Fin 625, i.val%5=2 ∨ i.val%5=3 →
      poly i.val%625=poly (i.val%125)%625 := by decide +kernel
  have b := tab ⟨x%625,by omega⟩ (by change x%625%5=2 ∨ x%625%5=3;omega)
  change poly (x%625)%625=poly (x%625%125)%625 at b
  rw [Nat.mod_mod_of_dvd _ (by decide : 125 ∣ 625)] at b
  exact Eq.trans (show SievePoly.F x%625=poly (x%625)%625 from h.trans a) b

set_option maxHeartbeats 5000000 in
theorem micro :
    ∀ i : Fin 125, i.val^2%25=14 ∨ i.val^2%25=24 →
    ∀ j : Fin 125, (i.val+j.val)%25=0 → poly j.val%625=(4*poly i.val)%625 →
      (j.val^2+121)%125=(6*(i.val^2+121))%125 ∨
      (j.val^2+121)%125=(16*(i.val^2+121))%125 := by decide +kernel

theorem tilt {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y)
    (eq : SievePoly.F y=4*SievePoly.F x)
    (a : x^2%25=14 ∨ x^2%25=24) (b : (x+y)%25=0) :
    (y^2-4)%125=(6*(x^2-4))%125 ∨ (y^2-4)%125=(16*(x^2-4))%125 := by
  have xs : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have ys : 16 ≤ y^2 := Nat.pow_le_pow_left hy 2
  have aa : x%5=2 ∨ x%5=3 := by
    have u : x^2%5=4 := by omega
    rw [Nat.pow_mod] at u
    have r : ∀ i : Fin 5, i.val^2%5=4 → i.val=2 ∨ i.val=3 := by decide
    exact r ⟨x%5,by omega⟩ u
  have c := mod625 hx aa
  have d := mod625 hy (by omega)
  have e : poly (y%125)%625=(4*poly (x%125))%625 := by
    rw [←d,eq,Nat.mul_mod,c,←Nat.mul_mod]
  have r := micro ⟨x%125,by omega⟩ (by
    change (x%125)^2%25=14 ∨ (x%125)^2%25=24
    rw [Nat.pow_mod,Nat.mod_mod_of_dvd _ (by decide : 25 ∣ 125),←Nat.pow_mod]
    exact a) ⟨y%125,by omega⟩ (by change (x%125+y%125)%25=0; omega) e
  have u : x^2%125=(x%125)^2%125 := Nat.pow_mod _ _ _
  have w : y^2%125=(y%125)^2%125 := Nat.pow_mod _ _ _
  change ((y%125)^2+121)%125=(6*((x%125)^2+121))%125 ∨
    ((y%125)^2+121)%125=(16*((x%125)^2+121))%125 at r
  omega

def Tilted (p q : ℕ) : Prop :=
  p%5=0 ∨ q%5=0 ∨ p%25=(6*q)%25 ∨ p%25=(16*q)%25

theorem code9 {x y p q : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y)
    (eq : SievePoly.F y=4*SievePoly.F x)
    (h : SideFive x y) (e : (x^2-4)*p=(y^2-4)*q) : Tilted p q := by
  have xs : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have ys : 16 ≤ y^2 := Nat.pow_le_pow_left hy 2
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · right; left
    have t := SieveAux.project (k:=0) (by decide : 0 < 25) e.symm (by rw [Nat.zero_mul];omega)
    rw [Nat.gcd_rec,show (y^2-4)%25=5 by omega,Nat.zero_mul] at t
    exact t
  · left
    have t := SieveAux.project (k:=0) (by decide : 0 < 25) e (by rw [Nat.zero_mul];omega)
    rw [Nat.gcd_rec,show (x^2-4)%25=5 by omega,Nat.zero_mul] at t
    exact t
  · right; right
    have z : Nat.gcd 125 (x^2-4)=5 := by
      have tab : ∀ i : Fin 125, i.val%25=10 ∨ i.val%25=20 → Nat.gcd i.val 125=5 := by decide
      rw [Nat.gcd_rec]
      apply tab ⟨(x^2-4)%125,by omega⟩
      change (x^2-4)%125%25=10 ∨ (x^2-4)%125%25=20
      omega
    have step (k : ℕ) (t : (y^2-4)%125=(k*(x^2-4))%125) :
        p%25=(k*q)%25 := by
      have w := SieveAux.project (by decide : 0<125) e t
      rw [z] at w
      exact w
    exact (tilt hx hy eq a b).imp (step 6) (step 16)

def Condition (p q : ℕ) : Prop :=
  (q%128=(44*p)%128 ∨ q%128=(76*p)%128) ∧
    (((p%9=q%9 ∨ p%3=0) ∧ Tilted p q) ∨ (p%3≠0 ∧ p%125=q%125))

theorem primitive_filter {n m p q g : ℕ}
    (lc : lcmInterval m 7 = lcmInterval n 7)
    (eq : SievePoly.F (m+4) = 4*SievePoly.F (n+4))
    (law : Cancellation n m) (cop : Nat.gcd q p=1)
    (z : (n+4)^2-4 = g*q) (w : (m+4)^2-4 = g*p) : Condition p q := by
  have e : ((n+4)^2-4)*p=((m+4)^2-4)*q := by rw [z,w];ring
  have a : 4 ≤ n+4 := by omega
  have b : 4 ≤ m+4 := by omega
  refine ⟨dyadic lc eq e,?_⟩
  rcases (allowed lc eq law).2.2 with ⟨u,v⟩|⟨u,v,t⟩
  · exact Or.inl ⟨code11 a b u e,code9 a b eq v e⟩
  · exact Or.inr ⟨code15 a b u eq cop z w,code13 a b v t e⟩

end RatioFour

/-! Actual residue classes, with a determinant divisibility interpretation.
At 3 and 5, (a,1) denotes p = a q and (1,b) denotes q = b p. -/
namespace RatioFour
open Finset

abbrev Dir := ℕ × ℕ
abbrev Index := ℕ × Dir × Dir

def Low : Finset Dir := {(0,1),(1,1),(3,1),(6,1)}
def High : Finset Dir := (range 9).image fun i => (1,i)
def Tilt : Finset Dir :=
  ((range 125).filter (fun i => i%5=0 ∨ i%25=6 ∨ i%25=16)).image (fun i => (i,1)) ∪
  ((range 125).filter (fun i => i%5=0)).image (fun i => (1,i))
def oddIndex := (Low ×ˢ Tilt) ∪ (High ×ˢ {(1,1)})
def indices : Finset Index := ({44,76} : Finset ℕ) ×ˢ oddIndex

theorem counts : Tilt.card = 60 ∧ Low.card = 4 ∧ High.card = 9 ∧ indices.card = 498 := by
  have t : Tilt.card=60 := by decide +kernel
  have l : Low.card=4 := by decide +kernel
  have h : High.card=9 := by decide +kernel
  have d : Disjoint (Low ×ˢ Tilt) (High ×ˢ {(1,1)}) := by
    rw [disjoint_left]
    intro z a b
    have u := (mem_product.mp a).2
    rw [mem_singleton.mp (mem_product.mp b).2] at u
    exact (by decide +kernel : (1,1) ∉ Tilt) u
  refine ⟨t,l,h,?_⟩
  rw [indices,card_product,oddIndex,card_union_of_disjoint d,
    card_product,card_product,l,h,t]
  decide

def witnessD (d p q : ℕ) (z : Dir) : Prop :=
  (z.2=1 ∧ p ≡ z.1*q [MOD d]) ∨ (z.1=1 ∧ q ≡ z.2*p [MOD d])

def Belongs (p q : ℕ) (i : Index) : Prop :=
  q ≡ i.1*p [MOD 128] ∧ witnessD 9 p q i.2.1 ∧ witnessD 125 p q i.2.2

theorem inv125 {q : ℕ} (h : q%5 ≠ 0) : ∃ u, q*u ≡ 1 [MOD 125] := by
  have t : ∀ k : Fin 125, k.val%5 ≠ 0 → k.val*k.val^99%125=1 := by decide +kernel
  have r := t ⟨q%125,by omega⟩ (by change q%125%5 ≠ 0;omega)
  refine ⟨(q%125)^99,?_⟩
  exact ((Nat.mod_modEq q 125).symm.mul_right _).trans (show q%125*(q%125)^99 ≡ 1 [MOD 125] from r)

theorem inv9 {q : ℕ} (h : q%3 ≠ 0) : ∃ u, q*u ≡ 1 [MOD 9] := by
  have t : ∀ k : Fin 9, k.val%3 ≠ 0 → k.val*k.val^5%9=1 := by decide
  have r := t ⟨q%9,by omega⟩ (by change q%9%3 ≠ 0;omega)
  exact ⟨(q%9)^5,((Nat.mod_modEq q 9).symm.mul_right _).trans
    (show q%9*(q%9)^5 ≡ 1 [MOD 9] from r)⟩

theorem slope {d q u : ℕ} (inv : q*u ≡ 1 [MOD d]) (p : ℕ) :
    p ≡ (p*u%d)*q [MOD d] := by
  have x := inv.symm.mul_left p
  rw [Nat.mul_one,Nat.mul_comm q u,←Nat.mul_assoc] at x
  exact x.trans ((Nat.mod_modEq (p*u) d).symm.mul_right q)

theorem push {d q u p k : ℕ} (inv : q*u ≡ 1 [MOD d]) (eq : p ≡ k*q [MOD d]) :
    p*u ≡ k [MOD d] := by
  have z := eq.mul_right u
  rw [Nat.mul_assoc k] at z
  exact (z.trans (inv.mul_left k)).trans (by rw [Nat.mul_one])

theorem tilt_key {p q : ℕ} (cop : Nat.gcd q p = 1) (t : Tilted p q) :
    ∃ z ∈ Tilt, witnessD 125 p q z := by
  by_cases zero : q%5=0
  · have unit : p%5≠0 := fun h => SieveAux.one_unit cop (by decide : 1<5) h zero
    obtain ⟨u,inv⟩ := inv125 unit
    have a : q*u%5=0 := by rw [Nat.mul_mod,zero,Nat.zero_mul]
    exact ⟨(1,q*u%125),mem_union.mpr (Or.inr (mem_image.mpr ⟨_,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),by omega⟩,rfl⟩)),
      Or.inr ⟨rfl,slope inv q⟩⟩
  obtain ⟨u,inv⟩ := inv125 zero
  have r : q*u ≡ 1 [MOD 25] := inv.of_dvd (by decide)
  have ax : (p*u%125)%5=0 ∨ (p*u%125)%25=6 ∨ (p*u%125)%25=16 := by
    rcases t with t|t|t|t
    · have a : p*u%5=0 := by rw [Nat.mul_mod,t,Nat.zero_mul]
      omega
    · contradiction
    · have a : p*u%25=6 := push (k:=6) r t
      omega
    · have a : p*u%25=16 := push (k:=16) r t
      omega
  exact ⟨(p*u%125,1),mem_union.mpr (Or.inl (mem_image.mpr ⟨_,
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),ax⟩,rfl⟩)),
    Or.inl ⟨rfl,slope inv p⟩⟩

theorem low_key {p q : ℕ} (cop : Nat.gcd q p = 1) (t : p%9=q%9 ∨ p%3=0) :
    ∃ z ∈ Low, witnessD 9 p q z := by
  rcases t with a|a
  · exact ⟨(1,1),by decide,Or.inl ⟨rfl,by rw [Nat.one_mul];exact a⟩⟩
  · obtain ⟨u,inv⟩ := inv9 (SieveAux.one_unit cop (by decide : 1<3) a)
    have r : p*u%3=0 := by rw [Nat.mul_mod,a,Nat.zero_mul]
    have t : ∀ i : Fin 9, i.val%3=0 → (i.val,1) ∈ Low := by decide
    exact ⟨(p*u%9,1),t ⟨p*u%9,by omega⟩ (by change p*u%9%3=0;omega),Or.inl ⟨rfl,slope inv p⟩⟩

theorem covers {p q : ℕ} (cop : Nat.gcd q p = 1) (c : Condition p q) :
    ∃ i ∈ indices, Belongs p q i := by
  have a : ∃ i ∈ ({44,76} : Finset ℕ), q ≡ i*p [MOD 128] := by
    rcases c.1 with v|v
    · exact ⟨44,by decide,v⟩
    · exact ⟨76,by decide,v⟩
  obtain ⟨i,hi,e⟩ := a
  rcases c.2 with ⟨l,t⟩|⟨h,g⟩
  · obtain ⟨j,hj,x⟩ := low_key cop l
    obtain ⟨k,hk,y⟩ := tilt_key cop t
    exact ⟨(i,j,k),mem_product.mpr ⟨hi,mem_union.mpr (Or.inl
      (mem_product.mpr ⟨hj,hk⟩))⟩,e,x,y⟩
  · obtain ⟨u,inv⟩ := inv9 h
    have y : (1,q*u%9) ∈ High := mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩
    exact ⟨(i,(1,q*u%9),(1,1)),mem_product.mpr ⟨hi,mem_union.mpr (Or.inr
      (mem_product.mpr ⟨y,mem_singleton_self _⟩))⟩,
      e,Or.inr ⟨rfl,slope inv q⟩,Or.inl ⟨rfl,by change p ≡ 1*q [MOD 125];rw [Nat.one_mul];exact g⟩⟩

end RatioFour

namespace RatioFour
open Finset

theorem between {p q u v k m : ℕ}
    (h : p ≡ k*q [MOD m]) (g : u ≡ k*v [MOD m]) :
    p*v ≡ u*q [MOD m] := by
  apply (h.mul_right v).trans
  rw [Nat.mul_assoc,Nat.mul_comm q v,← Nat.mul_assoc]
  exact (g.mul_right q).symm

theorem rev_between {p q u v k m : ℕ}
    (h : q ≡ k*p [MOD m]) (g : v ≡ k*u [MOD m]) :
    p*v ≡ u*q [MOD m] := by
  rw [Nat.mul_comm p v,Nat.mul_comm u q]
  exact between g h

theorem common {p q u v m : ℕ} {z : Dir}
    (h : witnessD m p q z) (g : witnessD m u v z) :
    p*v ≡ u*q [MOD m] := by
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rcases g with ⟨c,d⟩|⟨c,d⟩
  · exact between b d
  · rw [c,Nat.one_mul] at b
    rw [a,Nat.one_mul] at d
    exact (b.mul_right v).trans (by rw [Nat.mul_comm q v];exact d.mul_right q)
  · rw [c,Nat.one_mul] at b
    rw [a,Nat.one_mul] at d
    exact (b.symm.mul_right v).trans (by rw [Nat.mul_comm q v];exact d.symm.mul_right q)
  · exact rev_between b d

theorem determinant {p q u v : ℕ} {i : Index}
    (h : Belongs p q i) (g : Belongs u v i) : p*v ≡ u*q [MOD 144000] := by
  have r := rev_between h.1 g.1
  have s := common h.2.1 g.2.1
  have t := common h.2.2 g.2.2
  have w := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 125)).mp ⟨s,t⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 128 (9*125))).mp ⟨r,w⟩

end RatioFour

namespace RatioFour
open Finset

/- The signs at 2 and 7 are 6 and 4 in this encoding. The hypothesis
below is exactly the outstanding XOR condition on the two odd tables. -/
def OddLaw (n m : ℕ) : Prop :=
  ∀ a b : ℕ, ((n+4)%9,(m+4)%9,a) ∈ T3 →
    ((n+4)%25,(m+4)%25,b) ∈ T5 → Nat.xor a b = 2

theorem recover {n m : ℕ} (h : OddLaw n m) : Cancellation n m := by
  intro z hz _ j k
  obtain ⟨u,v,w⟩ := mem.mp hz
  have a : (n+4)%9 = z.2.1.1 := (congrArg Prod.fst j).symm
  have b : (m+4)%9 = z.2.1.2.1 := (congrArg Prod.snd j).symm
  have c : (n+4)%25 = z.2.2.1 := (congrArg Prod.fst k).symm
  have d : (m+4)%25 = z.2.2.2.1 := (congrArg Prod.snd k).symm
  have t : label z.1 = 6 := (by decide +kernel : ∀ i ∈ T2, label i = 6) _ u
  have l : Nat.xor (label z.2.1) (label z.2.2) = 2 :=
    h _ _ (by rw [a,b];exact v) (by rw [c,d];exact w)
  rw [checksum,t,l]
  rfl

def oddRows := T3.toFinset ×ˢ T5.toFinset

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4500000 in
theorem odd_count : 8*oddRows.card = 13800 ∧
    8*(oddRows.filter fun z => Nat.xor z.1.2.2 z.2.2.2 = 2).card = 944 := by
  decide +kernel

theorem centers : possible.card = 13800 ∧ remaining.card = 944 ∧
    (possible \ remaining).card = 12856 := by
  have tot : possible.card = 13800 := by
    rw [possible,card_image_of_injOn unique,rows,card_product,card_product]
    decide +kernel
  have sub : remaining ⊆ possible := Finset.image_mono restore (filter_subset _ rows)
  exact ⟨tot,pass_card,by rw [card_sdiff_of_subset sub,tot,pass_card]⟩

/- The two standard charts of the projective line over Z/l^e.
A primitive pair has a unit coordinate. Normalize the second when possible. -/
def chart (l d : ℕ) : Finset Dir :=
  ((range d).image fun i => (i,1)) ∪
    (((range d).filter fun i => i%l=0).image fun i => (1,i))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
theorem charts :
    (chart 2 128 ×ˢ chart 3 9 ×ˢ chart 5 125).card = 345600 ∧
    (({44,76} : Finset ℕ) ×ˢ chart 3 9 ×ˢ chart 5 125).card = 3600 ∧
    (({44,76} : Finset ℕ) ×ˢ Low ×ˢ Tilt).card = 480 ∧
    (({44,76} : Finset ℕ) ×ˢ High ×ˢ ({(1,1)} : Finset Dir)).card = 18 ∧
    indices.card = 498 := by
  have a : (chart 2 128).card = 192 := by decide +kernel
  have b : (chart 3 9).card = 12 := by decide +kernel
  have c : (chart 5 125).card = 150 := by decide +kernel
  obtain ⟨f,l,h,t⟩ := counts
  simp only [card_product,a,b,c,f,l,h,t]
  decide +kernel

/- Check distinctness as projective classes, including across the two
branches. In particular, the pair (1,1) at 5 never occurs in Tilt. -/
set_option maxRecDepth 28000 in
set_option maxHeartbeats 6000000 in
theorem at_five : ∀ i ∈ Tilt ∪ {(1,1)}, ∀ j ∈ Tilt ∪ {(1,1)},
    (i.1*j.2)%125=(j.1*i.2)%125 → i=j := by
  decide +kernel

theorem distinct {i j : Index} (a : i ∈ indices) (b : j ∈ indices)
    (d : i.1%128=j.1%128)
    (t : (i.2.1.1*j.2.1.2)%9=(j.2.1.1*i.2.1.2)%9)
    (f : (i.2.2.1*j.2.2.2)%125=(j.2.2.1*i.2.2.2)%125) : i=j := by
  have dy : ∀ x ∈ ({44,76} : Finset ℕ), ∀ y ∈ ({44,76} : Finset ℕ),
      x%128=y%128 → x=y := by decide +kernel
  obtain ⟨u,v⟩ := mem_product.mp a
  obtain ⟨w,z⟩ := mem_product.mp b
  refine Prod.ext (dy _ u _ w d) (Prod.ext ?_ ?_)
  · have low : ∀ x ∈ Low, ∀ y ∈ Low, (x.1*y.2)%9=(y.1*x.2)%9 → x=y := by decide +kernel
    have high : ∀ x ∈ High, ∀ y ∈ High, (x.1*y.2)%9=(y.1*x.2)%9 → x=y := by decide +kernel
    have no : (1,1) ∉ Tilt := by decide +kernel
    rcases mem_union.mp v with l|l <;> rcases mem_union.mp z with r|r
    · exact low _ (mem_product.mp l).1 _ (mem_product.mp r).1 t
    · have h := (mem_product.mp l).2
      have e := at_five _ (mem_union.mpr (Or.inl h)) _
        (mem_union.mpr (Or.inr (mem_product.mp r).2)) f
      rw [e,mem_singleton.mp (mem_product.mp r).2] at h
      exact (no h).elim
    · have h := (mem_product.mp r).2
      have e := at_five _ (mem_union.mpr (Or.inr (mem_product.mp l).2)) _
        (mem_union.mpr (Or.inl h)) f
      rw [←e,mem_singleton.mp (mem_product.mp l).2] at h
      exact (no h).elim
    · exact high _ (mem_product.mp l).1 _ (mem_product.mp r).1 t
  · have both {x : Dir × Dir} (h : x ∈ oddIndex) : x.2 ∈ Tilt ∪ {(1,1)} := by
      rcases mem_union.mp h with e|e
      · exact mem_union.mpr (Or.inl (mem_product.mp e).2)
      · exact mem_union.mpr (Or.inr (mem_product.mp e).2)
    exact at_five _ (both v) _ (both z) f

/- One direction detected by the tilt test. The remaining hypotheses do
not use reciprocity. This local comparison makes no existence assertion. -/
theorem excludes_four_mod_five {p q : ℕ} (cop : Nat.gcd q p = 1)
    (r : p%5=(4*q)%5) : ¬ Condition p q := by
  have t : q%5≠0 := by
    intro h
    have u : p%5=0 := by omega
    exact SieveAux.one_unit cop (by decide : 1<5) u h
  intro cond
  rcases cond.2 with ⟨_,a|a|a|a⟩|⟨_,a⟩ <;> omega

theorem full {n m : ℕ} (lc : lcmInterval m 7 = lcmInterval n 7)
    (eq : SievePoly.F (m+4) = 4*SievePoly.F (n+4)) :
    xy n m 3600 ∈ possible ∧ (n+4)%8=0 ∧ (m+4)%2=1 ∧
    ∃ p q g : ℕ, Nat.gcd q p = 1 ∧ (n+4)^2-4=g*q ∧ (m+4)^2-4=g*p ∧
      (q%128=(44*p)%128 ∨ q%128=(76*p)%128) ∧
      (OddLaw n m → xy n m 3600 ∈ remaining ∧ ((n+4)+(m+4))%5=0 ∧
        Condition p q ∧ ∃ i ∈ indices, Belongs p q i) := by
  let Z := (n+4)^2-4
  let W := (m+4)^2-4
  let g := Nat.gcd Z W
  let q := Z/g
  let p := W/g
  have zz : 16 ≤ (n+4)^2 := Nat.pow_le_pow_left (Nat.le_add_left 4 n) 2
  have zp : 0 < Z := by unfold Z; omega
  have cop : Nat.gcd q p = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left zp
  have z : (n+4)^2-4 = g*q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left Z W)).symm
  have w : (m+4)^2-4 = g*p := (Nat.mul_div_cancel' (Nat.gcd_dvd_right Z W)).symm
  obtain ⟨a,b,_⟩ := heads lc eq
  refine ⟨(necessary lc eq).1,a,b,p,q,g,cop,z,w,dyadic lc eq (by rw [z,w];ring),?_⟩
  intro parity
  have law := recover parity
  have t := primitive_filter lc eq law cop z w
  exact ⟨(after_parity lc eq law).1,(allowed lc eq law).1,t,covers cop t⟩

end RatioFour
open RatioFour

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3.H1 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [oddRows,T3,T5] using odd_count.1
  · simpa only [oddRows,T3,T5] using odd_count.2
  intro n m lc eq
  obtain ⟨_,a,b,p,q,g,cop,z,w,d,step⟩ := full lc eq
  exact ⟨a,b,p,q,g,cop,z,w,d,fun law => ⟨(step law).2.1,(step law).2.2.1⟩⟩
