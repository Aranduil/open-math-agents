import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2

-- Credit: @KoukiHama
/-!
For two disjoint length-seven intervals, separate the product ratio four.
There are two quite different tasks on the local side. The first is arithmetic,
including an unconditional dyadic restriction and a conditional finite sieve.
The second is the reciprocity constraint on the labels. Both apply without an
upper or lower cutoff on the first start. The third is the residual Diophantine
problem in the indicated directions, without a common-lcm assumption. The last
covers the 21 other ratios.

The primitive fraction p/q is ((m+4)^2-4)/((n+4)^2-4), as in Julsgaard,
preprint https://aixiv.online/pdf/2612.03214v1, Lemma 10.3. Compare also
his supplementary check of reciprocity for the 49 shared factors, commit
a81ae3e2cba9c05200dad6be2e576f235a57fd03 of T-Julsgaard/Erdos677.
Here the extra local labels encode four products of Hilbert symbols involving
additional lines on the curve. This reduction makes the required cancellation
a separate goal. It proves neither that goal nor nonexistence in the 498
remaining directions. The tag at 2 is 6, the tag at 7 is 4, hence the
required XOR of the tags at 3 and 5 is 2. The eight pairs modulo 16
combine with 25 and 69 pairs at 3 and 5. The XOR condition leaves 944
of these 13800 classes modulo 3600. The primitive directions modulo
128, 9 and 125 have 192, 12 and 150 possibilities before sieving.
The dyadic condition leaves 3600 of their 345600 combinations. The
two disjoint branches below allow 2*4*60 + 2*9*1 = 498 directions.
These are counts of candidate classes. No existence is asserted.
-/
namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3
open Finset

def H1 : Prop :=
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  let T3 : List (ℕ × ℕ × ℕ) := [
    (0,0,11),(0,3,11),(0,6,11),(1,1,12),(1,2,13),(1,7,11),
    (1,8,15),(2,1,9),(2,2,12),(2,7,15),(2,8,15),(3,0,11),
    (3,3,11),(3,6,11),(6,0,11),(6,3,11),(6,6,11),(7,1,15),
    (7,2,15),(7,7,8),(7,8,13),(8,1,15),(8,2,11),(8,7,9),
    (8,8,8)]
  let T5 : List (ℕ × ℕ × ℕ) := [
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
  let table := T3.toFinset ×ˢ T5.toFinset
  8*table.card = 13800 ∧
    8*(table.filter fun z => Nat.xor z.1.2.2 z.2.2.2 = 2).card = 944 ∧
  ∀ n m : ℕ, lcmInterval m 7 = lcmInterval n 7 → F (m+4) = 4*F (n+4) →
    (n+4)%8=0 ∧ (m+4)%2=1 ∧
    ∃ p q g : ℕ, Nat.gcd q p = 1 ∧ (n+4)^2-4=g*q ∧ (m+4)^2-4=g*p ∧
      (q%128=(44*p)%128 ∨ q%128=(76*p)%128) ∧
      ((∀ a b : ℕ, ((n+4)%9,(m+4)%9,a) ∈ T3 →
      ((n+4)%25,(m+4)%25,b) ∈ T5 → Nat.xor a b = 2) →
        ((n+4)+(m+4))%5=0 ∧ (q%128=(44*p)%128 ∨ q%128=(76*p)%128) ∧
          (((p%9=q%9 ∨ p%3=0) ∧
            (p%5=0 ∨ q%5=0 ∨ p%25=(6*q)%25 ∨ p%25=(16*q)%25)) ∨
           (p%3≠0 ∧ p%125=q%125)))

def H2 : Prop :=
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  let T3 : List (ℕ × ℕ × ℕ) := [
    (0,0,11),(0,3,11),(0,6,11),(1,1,12),(1,2,13),(1,7,11),
    (1,8,15),(2,1,9),(2,2,12),(2,7,15),(2,8,15),(3,0,11),
    (3,3,11),(3,6,11),(6,0,11),(6,3,11),(6,6,11),(7,1,15),
    (7,2,15),(7,7,8),(7,8,13),(8,1,15),(8,2,11),(8,7,9),
    (8,8,8)]
  let T5 : List (ℕ × ℕ × ℕ) := [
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
  ∀ n m : ℕ, n+7 ≤ m → lcmInterval m 7 = lcmInterval n 7 → F (m+4) = 4*F (n+4) →
    ∀ a b : ℕ, ((n+4)%9,(m+4)%9,a) ∈ T3 →
      ((n+4)%25,(m+4)%25,b) ∈ T5 → Nat.xor a b = 2

def H3 : Prop :=
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, 2^251840000 < n → n+7 ≤ m → F (m+4) = 4*F (n+4) →
    (n+4)%8=0 → (m+4)%2=1 → ((n+4)+(m+4))%5=0 →
    ∀ p q g : ℕ, Nat.gcd q p = 1 → (n+4)^2-4=g*q → (m+4)^2-4=g*p →
      ((q%128=(44*p)%128 ∨ q%128=(76*p)%128) ∧
       (((p%9=q%9 ∨ p%3=0) ∧
         (p%5=0 ∨ q%5=0 ∨ p%25=(6*q)%25 ∨ p%25=(16*q)%25)) ∨
        (p%3≠0 ∧ p%125=q%125))) → False

def H4 : Prop :=
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, 2^251840000 < n → n+7 ≤ m → lcmInterval m 7 = lcmInterval n 7 →
    ∀ a b : ℕ, (a,b) ∈ ([(1,2),(1,3),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)) → a*F (m+4) ≠ b*F (n+4)

-- Source of the transfer lemma: parent reduction on upstream main, PR 409960.
namespace SevenTransfer
open Finset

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

/- The excess of the product over the lcm depends only on the start modulo 60.
The finite table and its list of possible ratios are checked by the kernel. -/
set_option maxHeartbeats 4200000 in
theorem transfer {n m : Nat} (gap : n+7 ≤ m)
    (same : lcmInterval m 7 = lcmInterval n 7) :
    ∃ a b : Nat, (a,b) ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)) ∧
      0 < a ∧ b ≤ 60 ∧
      a * (fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9)) (m+4) = b * (fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9)) (n+4) := by
  let interval (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => Nat.lcm z (u+i+1)) j
  let prod7 (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => z*(u+i+1)) j
  let excess (u j : Nat) : Nat :=
    Nat.rec (motive:=fun _ => Nat) 1 (fun i z => z * Nat.gcd (u+i+1) (interval 0 i)) j
  have interval_step (r j : Nat) : interval r (j+1) = Nat.lcm (interval r j) (r+j+1) := rfl
  have prod_step (r j : Nat) : prod7 r (j+1) = prod7 r j * (r+j+1) := rfl
  have excess_step (r j : Nat) : excess r (j+1) = excess r j * Nat.gcd (r+j+1) (interval 0 j) := rfl
  have align (r j : Nat) : lcmInterval r j = interval r j := by
    induction j with
    | zero => change lcmInterval r 0 = 1; simp [lcmInterval]
    | succ j ih => rw [interval_succ, ih, interval_step, Nat.lcm_comm]
  have heq : interval m 7 = interval n 7 := (align m 7).symm.trans (same.trans (align n 7))
  have posI (n k : Nat) : 0 < interval n k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

  have mirror (n t k : Nat) :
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

  have product_excess (n k : Nat) : prod7 n k = excess n k * interval n k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h : Nat.gcd (n+k+1) (interval n k) = Nat.gcd (n+k+1) (interval 0 k) := mirror n 0 k
      rw [prod_step, ih, excess_step, interval_step, ← h,
        Nat.lcm_comm (interval n k), Nat.mul_assoc (excess n k) (Nat.gcd _ _),
        Nat.gcd_mul_lcm]
      ac_rfl

  have per60 (n k : Nat) (hk : k ≤ 7) : excess n k = excess (n%60) k := by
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

  have prod_eq (n : Nat) : ((fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9)) (n+4)) = prod7 n 7 := by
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

  let ratios : List (Nat × Nat) := [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  let vals : List Nat := [12,24,36,48,60,72,120,144,180,240,360,720]
  have tbl : ∀ i : Fin 60, excess i.val 7 ∈ vals := by decide +kernel
  have all (k : Nat) : excess k 7 ∈ vals := by
    rw [per60 k 7 (by decide)]
    exact tbl ⟨k%60,Nat.mod_lt k (by decide)⟩
  have rel : ∀ u ∈ vals, ∀ v ∈ vals, u < v →
      (ratios.any (fun ab => decide (0 < ab.1 ∧ ab.2 ≤ 60 ∧ ab.1*v = ab.2*u))) = true := by
    decide +kernel
  have lt : prod7 n 7 < prod7 m 7 := by
    have aux (k : Nat) : prod7 n (k+1) < prod7 m (k+1) := by
      induction k with
      | zero =>
        change 1*(n+1) < 1*(m+1)
        omega
      | succ k ih =>
        change prod7 n (k+1) * (n+(k+1)+1) < prod7 m (k+1) * (m+(k+1)+1)
        exact Nat.mul_lt_mul_of_lt_of_lt ih (by omega)
    exact aux 6
  rw [product_excess, product_excess, heq] at lt
  have hs := rel _ (all n) _ (all m) (Nat.lt_of_mul_lt_mul_right lt)
  obtain ⟨⟨a,b⟩,hr,hh⟩ := List.any_eq_true.mp hs
  have hh' : 0 < a ∧ b ≤ 60 ∧ a * excess m 7 = b * excess n 7 := of_decide_eq_true hh
  refine ⟨a,b,hr,hh'.1,hh'.2.1,?_⟩
  rw [prod_eq,prod_eq,product_excess,product_excess,heq,← Nat.mul_assoc,hh'.2.2,Nat.mul_assoc]
end SevenTransfer

theorem omit_four : ∀ t ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)), t ≠ (1,4) → t ∈ ([(1,2),(1,3),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)) := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2.H4 := by
  intro arith parity residual other m n high gap lc
  obtain ⟨a,b,row,_,_,eq⟩ := SevenTransfer.transfer gap lc
  by_cases r : (a,b) = (1,4)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
    rw [Nat.one_mul] at eq
    obtain ⟨hx,hy,p,q,g,cop,z,w,_,filtered⟩ := arith.2.2 n m lc eq
    obtain ⟨s,t⟩ := filtered (parity n m gap lc eq)
    exact residual n m high gap eq hx hy s p q g cop z w t
  · exact other n m high gap lc a b (omit_four _ row r) eq

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3
