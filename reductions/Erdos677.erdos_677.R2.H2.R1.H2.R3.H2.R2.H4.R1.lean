import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2

-- Reduction of Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H4
-- Credit: @KoukiHama
/-
# A necessary square and a small remainder at an exceptional approximation

Put X = n+4 = gq, Y = m+4 = gp in lowest terms. There is no upper bound
on X, Y or q. The first input is a height estimate for large solutions
of the product equation. It can use the high-range construction in
PR 414713 without its original upper cutoff.

The remaining question concerns only the integer numerator and denominator
of a very good one-sided approximation to a seventh root. Write
D = b q^7 - a p^7, T = 14 (b q^5 - a p^5), C = b q^3 - a p^3 and A = b q - a p.
After cancelling g the equation is cubic in w = g^2. The next lower
coefficients give q^2 C ≤ 2 (T/14), q^2 A ≤ 2 C. They show that the
*integer quotient* of T by D must be w, and that its remainder lies
strictly between zero and 8D/q^2. In addition w divides 36 A. This last
divisibility forces a large minimum denominator independent of any
continued fraction computation.

The second input excludes just the approximations passing these filters.
The reduction does not assert this input, or use a conjectured effective
irrationality measure as a theorem. It does not depend on the finite H3 data.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R1

def H1 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  let F := (fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9))
  ∀ a b, (a,b) ∈ ratios → ∀ g p q : Nat, 0 < g → 0 < q → Nat.gcd q p = 1 →
    q < p → p < 2*q → 2^251840000 < g*q → a*F (g*p) = b*F (g*q) →
    q^8100 ≤ 2^30002429 * (g*q)^6947

def H2 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  ∀ a b, (a,b) ∈ ratios → ∀ p q : Nat, Nat.gcd q p = 1 →
    q < p → p < 2*q → 2^167893329 < q →
    let D := b*q^7-a*p^7
    let T := 14*(b*q^5-a*p^5)
    0 < D → D^10000 < q^46681 → 0 < T%D → q^2*(T%D) < 8*D →
      T/D ∣ 36*(b*q-a*p) → ∀ g : Nat, T/D ≠ g^2

open Finset


-- Source of the transfer lemma: parent reduction on upstream main, PR 409960.
namespace SevenClosed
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
private theorem transfer {n m : Nat} (gap : n+7 ≤ m)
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

end SevenClosed


/-
Integer estimates for the unbounded part of the length-seven problem.
Everything here uses integer arithmetic. The numerator is p, the denominator
is q, and x is the center of the earlier interval. Neither q nor x is capped.
-/
namespace SepticTail

theorem raise_lt {x y n : Nat} (h : x^n < y^n) : x < y := by
  apply Nat.lt_of_not_ge
  intro h'
  exact Nat.not_le_of_lt h (Nat.pow_le_pow_left h' n)

theorem descent {x q E N h u d r k c : Nat}
    (pos : 0 < x)
    (low : 2^E ≤ x)
    (height : q^N ≤ 2^h*x^u)
    (balance : k+u*r = (2*d)*N)
    (saving : c*N+h*r < E*k) :
    2^c*q^r < x^(2*d) := by
  have gain : 2^(c*N+h*r) < x^k := by
    apply Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) saving)
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left low _
  apply raise_lt (n:=N)
  calc
    _ = 2^(c*N)*(q^N)^r := by
      rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm r N,Nat.pow_mul q N]
    _ ≤ 2^(c*N)*(2^h*x^u)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left height r)
    _ = 2^(c*N+h*r)*x^(u*r) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
    _ < x^k*x^(u*r) := Nat.mul_lt_mul_of_pos_right gain (Nat.pow_pos pos)
    _ = _ := by rw [← Nat.pow_add,balance,Nat.pow_mul]

theorem exceptional {E x q D : Nat}
    (saving : (10*10000)*8100+30002429*23319 < E*2907) (hx : 0 < x) (hq : 0 < q)
    (low : 2^E ≤ x)
    (height : q^8100 ≤ 2^30002429 * x^6947)
    (loss : D*x^2 ≤ 840*q^7) :
    D^10000 < q^46681 := by
  have gain := descent (d:=10000) (r:=23319) (k:=2907) (c:=10*10000)
      hx low height (by decide) saving
  have power := Nat.pow_le_pow_left loss 10000
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at power
  have eff : 840^10000 * q^23319 < x^(2*10000) := by
    rw [Nat.pow_mul] at gain
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 840 ≤ 2^10) 10000)) gain
  apply Nat.lt_of_mul_lt_mul_right (a:=x^(2*10000))
  apply Nat.lt_of_le_of_lt power
  calc
    _ = q^46681 * (840^10000*q^23319) := by
      rw [Nat.mul_left_comm (q^46681),← Nat.pow_add]
    _ < _ := Nat.mul_lt_mul_of_pos_left eff (Nat.pow_pos hq)

theorem lower_q {E R x q : Nat} (m : 12+R*3 ≤ E*2) (low : 2^E < x)
    (upper : x^2 ≤ 2160*q^3) :
    2^R < q := by
  apply Nat.lt_of_not_ge
  intro h
  have lo := Nat.pow_lt_pow_left low (by decide : 2 ≠ 0)
  have hi := Nat.mul_le_mul (by decide : 2160 ≤ 2^12) (Nat.pow_le_pow_left h 3)
  rw [← Nat.pow_mul, ← Nat.pow_add] at hi
  rw [← Nat.pow_mul] at lo
  exact Nat.not_le_of_lt lo (Nat.le_trans upper
    (Nat.le_trans hi (Nat.pow_le_pow_right (by decide) m)))

end SepticTail

namespace SepticTail


theorem up {a b p q i : Nat} (hpq : q ≤ p)
    (h : a*p^(i+2) < b*q^(i+2)) : a*p^i < b*q^i := by
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq 2)) h)

theorem sequence {a b p q i U V W : Nat} (hp : 0 < p) (hpq : q ≤ p)
    (e₀ : b*q^i = a*p^i + U)
    (e₁ : b*q^(i+2) = a*p^(i+2) + V)
    (e₂ : b*q^(i+2+2) = a*p^(i+2+2) + W) :
    q^2*U ≤ 2*V := by
  rw [Nat.pow_add q i 2, Nat.pow_add p i 2, ← Nat.mul_assoc, ← Nat.mul_assoc, e₀] at e₁
  rw [Nat.pow_add q (i+2) 2, Nat.pow_add p (i+2) 2,
      Nat.pow_add q i 2, Nat.pow_add p i 2, ← Nat.mul_assoc, ← Nat.mul_assoc,
      ← Nat.mul_assoc, ← Nat.mul_assoc, e₀] at e₂
  have recu : p^2*(q^2*U)+W = (p^2+q^2)*V := by grind
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hp : 0 < p^2)
  calc
    _ ≤ p^2*(q^2*U)+W := Nat.le_add_right _ _
    _ = _ := recu
    _ ≤ (p^2+p^2)*V := Nat.mul_le_mul_right V (Nat.add_le_add_left (Nat.pow_le_pow_left hpq _) _)
    _ = _ := by grind

theorem expansion {x : Nat} (hx : 4 ≤ x) :
    (x * (x^2 - 1) * (x^2 - 4) * (x^2 - 9)) + 14*x^5 + 36*x = x^7 + 49*x^3 := by
  have hx' : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have h₁ : x^2-1+1 = x^2 := Nat.sub_add_cancel (by omega)
  have h₂ : x^2-4+4 = x^2 := Nat.sub_add_cancel (by omega)
  have h₃ : x^2-9+9 = x^2 := Nat.sub_add_cancel (by omega)
  grind

theorem cubic {a b g q p D B C A : Nat}
    (hg : 0 < g) (hx : 4 ≤ g*q) (hy : 4 ≤ g*p)
    (e₁ : b*q^1 = a*p^1 + A) (e₃ : b*q^3 = a*p^3 + C)
    (e₅ : b*q^5 = a*p^5 + B) (e₇ : b*q^7 = a*p^7 + D)
    (prod : a*(g*p * ((g*p)^2-1) * ((g*p)^2-4) * ((g*p)^2-9)) = b*(g*q * ((g*q)^2-1) * ((g*q)^2-4) * ((g*q)^2-9))) :
    D*(g^2)^3 + 49*C*g^2 = 14*B*(g^2)^2 + 36*A := by
  have r := congrArg (fun z => a*z) (expansion hy)
  have l := congrArg (fun z => b*z) (expansion hx)
  rw [Nat.mul_add,Nat.mul_add,prod] at r
  rw [Nat.mul_add,Nat.mul_add] at l
  have lift {i T : Nat} (e : b*q^i = a*p^i+T) :
      b*(g*q)^i = a*(g*p)^i + g^i*T := by
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_left_comm b,e,Nat.mul_add,Nat.mul_left_comm a]
  have m₁ := lift e₁
  simp only [Nat.pow_one] at m₁
  rw [Nat.mul_add a ((g*p)^7), Nat.mul_left_comm a 14,
    Nat.mul_left_comm a 36, Nat.mul_left_comm a 49] at r
  rw [Nat.mul_add b ((g*q)^7), Nat.mul_left_comm b 14,
    Nat.mul_left_comm b 36, Nat.mul_left_comm b 49, m₁,lift e₃,lift e₅,lift e₇] at l
  have main : g^7*D + 49*(g^3*C) = 14*(g^5*B) + 36*(g*A) := by omega
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    _ = g^7*D + 49*(g^3*C) := by grind only
    _ = _ := main
    _ = _ := by grind only

end SepticTail

namespace SepticTail

theorem quotient_square {q w D B C A : Nat}
    (hw : 0 < w) (hq : 8 ≤ q) (ha : 0 < A)
    (ac : q^2*A ≤ 2*C) (cb : q^2*C ≤ 2*B)
    (eq : D*w^3 + 49*C*w = 14*B*w^2 + 36*A) :
    w ∣ 36*A ∧ 14*B/D = w ∧ 0 < 14*B%D ∧ q^2*(14*B%D) < 8*D := by
  have eq' : w*(D*w^2+49*C) = w*(14*B*w) + 36*A := by
    calc
      _ = D*w^3 + 49*C*w := by grind only
      _ = _ := eq
      _ = _ := by grind only
  have dv : w ∣ 36*A := by
    refine ⟨D*w^2+49*C-14*B*w, ?_⟩
    rw [Nat.mul_sub, eq']
    omega
  refine ⟨dv,?_⟩
  obtain ⟨s, hs⟩ := dv
  rw [hs,← Nat.mul_add] at eq'
  have ec := Nat.eq_of_mul_eq_mul_left hw eq'
  have st : 0 < s := by
    apply Nat.lt_of_not_ge
    intro nn
    have z : s = 0 := by omega
    rw [z,Nat.mul_zero] at hs
    omega
  have sb : s ≤ 36*A := hs.symm ▸ Nat.le_mul_of_pos_left s hw
  have big : 64 ≤ q^2 := Nat.pow_le_pow_left hq 2
  have ca : 64*A ≤ 2*C := Nat.le_trans (Nat.mul_le_mul_right A big) ac
  have bt : D*w < 14*B := by
    apply Nat.lt_of_mul_lt_mul_right (a:=w)
    rw [Nat.mul_assoc,← Nat.pow_two]
    omega
  let R := 14*B - D*w
  have rp : 0 < R := Nat.sub_pos_of_lt bt
  have re : D*w + R = 14*B := Nat.add_sub_of_le (Nat.le_of_lt bt)
  have rs : R*w+s = 49*C := by
    rw [← re,Nat.add_mul,Nat.mul_assoc,← Nat.pow_two] at ec
    omega
  have upper : q^2*(R*w) < 7*(D*w+R) := by
    calc
      _ < q^2*(49*C) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = 49*(q^2*C) := Nat.mul_left_comm _ _ _
      _ ≤ 49*(2*B) := Nat.mul_le_mul_left _ cb
      _ = _ := by rw [re]; omega
  have bound : q^2*R < 8*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=w)
    have z := Nat.mul_le_mul_right R big
    have zz := Nat.le_mul_of_pos_right (q^2*R) hw
    rw [← Nat.mul_assoc] at upper
    rw [Nat.mul_assoc 8]
    omega
  have small : R < D := by
    have z := Nat.mul_le_mul_right R big
    omega
  have qval : 14*B/D = w := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm w D];omega
    · rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm w D];omega
  have mval : 14*B%D = R := by
    have h := Nat.mod_add_div (14*B) D
    rw [qval] at h
    omega
  exact ⟨qval, mval.symm ▸ rp, by rw [mval];exact bound⟩

end SepticTail

namespace SepticTail

theorem center_loss {g p q a b D : Nat} (hg : 0 < g)
    (diff : b*q^7 = a*p^7+D)
    (loss : b*(g*q)^7 ≤ a*(g*p)^7 + 840*(g*q)^5) :
    D*(g*q)^2 ≤ 840*q^7 := by
  rw [Nat.mul_pow, Nat.mul_pow g p, Nat.mul_left_comm b,
      Nat.mul_left_comm a,diff, Nat.mul_add] at loss
  have h : g^7*D ≤ 840*(g*q)^5 := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hg : 0 < g^5)
  calc
    _ = g^7*D*q^2 := by grind only
    _ ≤ 840*(g*q)^5*q^2 := Nat.mul_le_mul_right _ h
    _ = _ := by grind only

theorem eight {E x q D : Nat} (ge : 16 ≤ E) (low : 2^E < x)
    (hd : 0 < D) (loss : D*x^2 ≤ 840*q^7) : 8 ≤ q := by
  have h' : 2^16 < x := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide : 0 < 2) ge) low
  by_cases h : 8 ≤ q
  · exact h
  · have l := Nat.pow_lt_pow_left h' (by decide : 2 ≠ 0)
    have t := Nat.le_mul_of_pos_left (x^2) hd
    have r := Nat.mul_le_mul_left 840 (Nat.pow_le_pow_left (by omega : q ≤ 7) 7)
    omega

theorem center_size {g p q a b : Nat}
    (hb : b ≤ 60) (ha : a*p < b*q)
    (dv : g^2 ∣ 36*(b*q-a*p)) :
    (g*q)^2 ≤ 2160*q^3 := by
  have h₀ := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 36) (Nat.sub_pos_of_lt ha)) dv
  have h₁ := Nat.mul_le_mul_right q hb
  have h₂ : g^2 ≤ 2160*q := by omega
  calc
    _ = g^2*q^2 := Nat.mul_pow _ _ _
    _ ≤ 2160*q*q^2 := Nat.mul_le_mul_right _ h₂
    _ = _ := by grind only

theorem data {E R a b g p q : Nat}
    (ge : 16 ≤ E) (saving : (10*10000)*8100+30002429*23319 < E*2907)
    (m : 12+R*3 ≤ E*2)
    (hg : 0 < g) (hq : 0 < q) (hpq : q < p) (hb : b ≤ 60)
    (hx : 4 ≤ g*q) (prod : a*(g*p * ((g*p)^2-1) * ((g*p)^2-4) * ((g*p)^2-9)) = b*(g*q * ((g*q)^2-1) * ((g*q)^2-4) * ((g*q)^2-9)))
    (low : 2^E < g*q)
    (lt : a*(g*p)^7 < b*(g*q)^7)
    (loss : b*(g*q)^7 ≤ a*(g*p)^7 + 840*(g*q)^5)
    (bound : q^8100 ≤ 2^30002429 * (g*q)^6947) :
    let D := b*q^7 - a*p^7
    let T := 14*(b*q^5 - a*p^5)
    2^R < q ∧ 0 < D ∧ D^10000 < q^46681 ∧
    0 < T%D ∧ q^2*(T%D) < 8*D ∧ T/D = g^2 ∧ T/D ∣ 36*(b*q-a*p) := by
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_left_comm a,Nat.mul_left_comm b] at lt
  have h₇ := Nat.lt_of_mul_lt_mul_left lt
  have h₅ := up (i:=5) (Nat.le_of_lt hpq) h₇
  have h₃ := up (i:=3) (Nat.le_of_lt hpq) h₅
  have h₁ := up (i:=1) (Nat.le_of_lt hpq) h₃
  have e₇ := (Nat.add_sub_of_le (Nat.le_of_lt h₇)).symm
  have e₅ := (Nat.add_sub_of_le (Nat.le_of_lt h₅)).symm
  have e₃ := (Nat.add_sub_of_le (Nat.le_of_lt h₃)).symm
  have e₁ := (Nat.add_sub_of_le (Nat.le_of_lt h₁)).symm
  have hp := Nat.lt_trans hq hpq
  have ac := sequence (i:=1) hp (Nat.le_of_lt hpq) e₁ e₃ e₅
  have cb := sequence (i:=3) hp (Nat.le_of_lt hpq) e₃ e₅ e₇
  have hy := Nat.le_trans hx (Nat.mul_le_mul_left g (Nat.le_of_lt hpq))
  have ce := cubic hg hx hy e₁ e₃ e₅ e₇ prod
  have lp := center_loss hg e₇ loss
  have hD := Nat.sub_pos_of_lt h₇
  have big := eight ge low hD lp
  obtain ⟨dv,eq,rl,ru⟩ := quotient_square (Nat.pow_pos hg) big (Nat.sub_pos_of_lt h₁) ac cb ce
  simp only [Nat.pow_one] at h₁ dv
  have sz := center_size hb h₁ dv
  exact ⟨lower_q m low sz,hD,exceptional saving (Nat.mul_pos hg hq) hq (Nat.le_of_lt low) bound lp,
    rl,ru,eq, by rw [eq];exact dv⟩

end SepticTail

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem at_range {E R : Nat}
    (ge : 16 ≤ E) (saving : (10*10000)*8100+30002429*23319 < E*2907)
    (mR : 12+R*3 ≤ E*2)
    (height :
      let ratios : List (Nat × Nat) :=
        [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
         (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
      let F := (fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9))
      ∀ a b, (a,b) ∈ ratios → ∀ g p q : Nat, 0 < g → 0 < q → Nat.gcd q p = 1 →
        q < p → p < 2*q → 2^E < g*q → a*F (g*p) = b*F (g*q) →
        q^8100 ≤ 2^30002429 * (g*q)^6947
    
    ) (sieve :
      let ratios : List (Nat × Nat) :=
        [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
         (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
      ∀ a b, (a,b) ∈ ratios → ∀ p q : Nat, Nat.gcd q p = 1 →
        q < p → p < 2*q → 2^R < q →
        let D := b*q^7-a*p^7
        let T := 14*(b*q^5-a*p^5)
        0 < D → D^10000 < q^46681 → 0 < T%D → q^2*(T%D) < 8*D →
          T/D ∣ 36*(b*q-a*p) → ∀ g : Nat, T/D ≠ g^2) :
    ∀ m n : Nat, 2^E < n → n+7 ≤ m → lcmInterval m 7 ≠ lcmInterval n 7 := by
  intro m n high gap same
  obtain ⟨a,b,hab,ha,hb,eq⟩ := SevenClosed.transfer gap same
  have hx : 4 ≤ n+4 := by omega
  have hxy : n+4 < m+4 := by omega
  obtain ⟨strict,loss⟩ := OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2.ratio_power hx hxy ha hb eq
  have lt : m+4 < 2*(n+4) := by
    apply Nat.lt_of_not_ge
    intro h
    have h₃ := Nat.pow_le_pow_left h 7
    rw [Nat.mul_pow] at h₃
    have h₄ := Nat.mul_le_mul_right ((n+4)^7) hb
    have h₅ := Nat.mul_le_mul_right ((m+4)^7) ha
    rw [Nat.one_mul] at h₅
    omega
  have low : 2^E < n+4 := Nat.lt_of_lt_of_le high (Nat.le_add_right _ _)
  let g := Nat.gcd (n+4) (m+4)
  let q := (n+4)/g
  let p := (m+4)/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have cop : Nat.gcd q p = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left (by omega)
  have ex : g*q = n+4 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ey : g*p = m+4 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hq : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro qz
    rw [qz,Nat.mul_zero] at ex
    exact Nat.succ_ne_zero (n+3) ex.symm
  rw [← ex, ← ey] at hxy lt eq strict loss
  rw [← ex] at hx low
  have hpq := Nat.lt_of_mul_lt_mul_left hxy
  rw [Nat.mul_left_comm 2] at lt
  have hp := Nat.lt_of_mul_lt_mul_left lt
  have bound := height a b hab g p q hg hq cop hpq hp low eq
  obtain ⟨big,pos,rare,rl,ru,sq,dv⟩ := SepticTail.data ge saving mR hg hq hpq hb hx eq low strict loss bound
  exact sieve a b hab p q cop hpq hp big pos rare rl ru dv g sq

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2.H4 := by
  exact at_range (E:=251840000) (R:=167893329) (by decide) (by decide) (by decide)

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R1
