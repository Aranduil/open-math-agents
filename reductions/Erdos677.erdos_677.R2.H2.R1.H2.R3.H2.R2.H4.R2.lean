import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H4.R2 of step Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H4
-- Credit: @KoukiHama
/-
# A two-sided strip and two simultaneous shifted squares for the large-start case

Write Z = (n+4)^2-4 and W = (m+4)^2-4. The folded polynomial is
G(Z) = Z^7 - 42 Z^5 - 44 Z^4 + 465 Z^3 + 900 Z^2.
For the change of variable see Julsgaard, section 10, and Wang, section 6.6.
Use W/Z = p/q in lowest terms, Z = g*q, W = g*p. There is no upper cutoff.

The first input gives two height bounds on the folded curve. They have
opposite directions. In particular the double zero at the origin can be
used to bound g from above. Together the bounds force q > 2^359423750 and
a narrow interval for D = b^2*q^7-a^2*p^7. Both ends of that interval matter:
an approximation that is too accurate also fails the test.

The remaining test uses no curve equation. For each primitive p/q in
the strip, at most one g can pass the strict rounding inequalities.
It must also obey the stated divisibility and small remainder bounds,
and both g*q+4 and g*p+4 must be squares. This reduction leaves the
exclusion of those exceptional approximations as a separate input.
It does not assume the finite continued fraction computation.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2

def H1 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  let G := fun z : Nat => (z+4)*(z+3)^2*z^2*(z-5)^2
  ∀ a b, (a,b) ∈ ratios → ∀ g p q : Nat, 0 < g → 0 < q → Nat.gcd q p = 1 →
    4096 ≤ g*q → g*q ≤ g*p → g*p ≤ 8*(g*q) → 2^503679999 ≤ g*q →
    a^2*G (g*p) = b^2*G (g*q) →
    q^8080 ≤ 2^71964624*(g*q)^5775 ∧ (g*q)^10338 ≤ 2^71954076*q^14487

def H2 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  ∀ a b, (a,b) ∈ ratios → ∀ p q : Nat, Nat.gcd q p = 1 → q < p → 2^359423750 < q →
    let D := b^2*q^7-a^2*p^7
    let T := 42*(b^2*q^5-a^2*p^5)
    0 < D → q^4339159 < D^1033800 → D^577500 < q^2426541 →
    ∀ g : Nat, 0 < g → g ∣ 900*(b^2*q^2-a^2*p^2) →
      D*(g-1)^2 < T → T < D*g^2 → q*(D*g^2-T) < 3*D*g →
        ∀ x y : Nat, g*q+4 = x^2 → g*p+4 ≠ y^2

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

namespace NarrowStrip

theorem low_term {q z D A M h r : Nat} (hq : 0 < q)
    (loss : q^7 ≤ 2*D*z^2) (upper : z^A ≤ 2^h*q^M)
    (expr : r+M*2 = 7*A) : q^r ≤ 2^(A+h*2)*D^A := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hq : 0 < q^(M*2))
  calc
    _ = (q^7)^A := by rw [← Nat.pow_add,expr,Nat.pow_mul]
    _ ≤ (2*D*z^2)^A := Nat.pow_le_pow_left loss A
    _ = 2^A*D^A*(z^A)^2 := by
      rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm 2 A,Nat.pow_mul z]
    _ ≤ 2^A*D^A*(2^h*q^M)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 2)
    _ = _ := by
      rw [Nat.mul_pow (2^h),← Nat.pow_mul,← Nat.pow_mul,Nat.pow_add]
      ring

theorem high_term {q z D B N c r : Nat} (hq : 0 < q)
    (loss : D*z^2 ≤ 2^18*q^7) (upper : q^N ≤ 2^c*z^B)
    (expr : N*2+r=7*B) : D^B ≤ 2^(c*2+18*B)*q^r := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hq : 0 < q^(N*2))
  calc
    _ = (q^N)^2*D^B := by rw [Nat.pow_mul]
    _ ≤ (2^c*z^B)^2*D^B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left upper 2)
    _ = 2^(c*2)*(D*z^2)^B := by
      rw [Nat.mul_pow,Nat.mul_pow D,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
        Nat.mul_comm 2 B]
      ring
    _ ≤ 2^(c*2)*(2^18*q^7)^B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left loss B)
    _ = _ := by
      rw [Nat.mul_pow (2^18),← Nat.pow_mul,← Nat.pow_mul,← expr,Nat.pow_add q,
        Nat.pow_add 2]
      ring

theorem lower_strip {q D E c r A s u : Nat}
    (hD : 0 < D) (big : 2^E < q) (h : q^r ≤ 2^c*D^A)
    (hc : c*100 ≤ E*41) (hr : 41+s = r*100) (hu : A*100=u) :
    q^s < D^u := by
  have p : (2^c)^100 < q^41 := by
    rw [← Nat.pow_mul]
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left big (by decide : 41 ≠ 0)
  apply Nat.lt_of_mul_lt_mul_left (a:=q^41)
  calc
    _ = (q^r)^100 := by rw [← Nat.pow_add,hr,Nat.pow_mul]
    _ ≤ (2^c*D^A)^100 := Nat.pow_le_pow_left h 100
    _ = (2^c)^100*D^u := by rw [Nat.mul_pow,←Nat.pow_mul D,hu]
    _ < _ := Nat.mul_lt_mul_of_pos_right p (Nat.pow_pos hD)

theorem upper_strip {q D E c r B s u : Nat}
    (big : 2^E < q) (h : D^B ≤ 2^c*q^r)
    (hc : c*100 ≤ E*41) (hr : 41+r*100 = s) (hu : B*100=u) :
    D^u < q^s := by
  have p : (2^c)^100 < q^41 := by
    rw [← Nat.pow_mul]
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left big (by decide : 41 ≠ 0)
  have hq := Nat.lt_of_le_of_lt (Nat.zero_le _) big
  calc
    _ = (D^B)^100 := by rw [←hu,Nat.pow_mul]
    _ ≤ (2^c*q^r)^100 := Nat.pow_le_pow_left h 100
    _ = (2^c)^100*q^(r*100) := by rw [Nat.mul_pow,Nat.pow_mul q]
    _ < q^41*q^(r*100) := Nat.mul_lt_mul_of_pos_right p (Nat.pow_pos hq)
    _ = _ := by rw [←Nat.pow_add,hr]

theorem lower_q {z q L E A M h : Nat}
    (big : 2^L ≤ z) (upper : z^A ≤ 2^h*q^M) (gap : h+E*M < L*A) : 2^E < q := by
  apply Nat.lt_of_not_ge
  intro hq
  have k := Nat.le_trans (Nat.pow_le_pow_left big A) (Nat.le_trans upper
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq M)))
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add] at k
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) gap) k

theorem strip {z q D : Nat} (big : 2^503679999 ≤ z)
    (upper : q^8080 ≤ 2^71964624*z^5775)
    (lower : z^10338 ≤ 2^71954076*q^14487)
    (hD : 0 < D) (lo : q^7 ≤ 2*D*z^2) (hi : D*z^2 ≤ 2^18*q^7) :
    2^359423750 < q ∧ q^4339159 < D^1033800 ∧ D^577500 < q^2426541 := by
  have low := lower_q (E:=359423750) big lower (by decide)
  have hq := Nat.lt_of_le_of_lt (Nat.zero_le _) low
  have h₁ := low_term (r:=43392) hq lo lower (by decide)
  have h₂ := high_term (r:=24265) hq hi upper (by decide)
  exact ⟨low,lower_strip hD low h₁ (by decide) (by decide) (by decide),
    upper_strip low h₂ (by decide) (by decide) (by decide)⟩

theorem primitive_scale {a b g p q : Nat} (hg : 0 < g)
    (less : a*(g*p)^7 < b*(g*q)^7)
    (lo : (g*q)^5 ≤ 2*(b*(g*q)^7-a*(g*p)^7))
    (hi : (b*(g*q)^7-a*(g*p)^7) ≤ 154800*(g*q)^5) :
    a*p^7 < b*q^7 ∧ q^7 ≤ 2*(b*q^7-a*p^7)*(g*q)^2 ∧
      (b*q^7-a*p^7)*(g*q)^2 ≤ 2^18*q^7 := by
  let D := b*q^7-a*p^7
  have e : b*(g*q)^7-a*(g*p)^7 = g^7*D := by
    rw [Nat.mul_pow,Nat.mul_pow g p,Nat.mul_left_comm b,Nat.mul_left_comm a,←Nat.mul_sub]
  rw [e] at lo hi
  rw [Nat.mul_pow g p,Nat.mul_pow g q,Nat.mul_left_comm b,Nat.mul_left_comm a] at less
  refine ⟨Nat.lt_of_mul_lt_mul_left less,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hg : 0 < g^7)
    calc
      _ = (g*q)^5*(g*q)^2 := by rw [←Nat.pow_add,Nat.mul_pow]
      _ ≤ 2*(g^7*D)*(g*q)^2 := Nat.mul_le_mul_right _ lo
      _ = _ := by unfold D;ring
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hg : 0 < g^7)
    calc
      _ = (g^7*D)*(g*q)^2 := by rw [Nat.mul_assoc]
      _ ≤ 154800*(g*q)^5*(g*q)^2 := Nat.mul_le_mul_right _ hi
      _ = 154800*(g*q)^7 := by rw [Nat.mul_assoc,←Nat.pow_add]
      _ ≤ 2^18*(g*q)^7 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [Nat.mul_pow,Nat.mul_left_comm]
end NarrowStrip

theorem square {F : Nat → Nat} (ef : ∀ x, F x = x*(x^2-1)*(x^2-4)*(x^2-9))
    {G : Nat → Nat} (eg : ∀ z, G z = (z+4)*(z+3)^2*z^2*(z-5)^2)
    {x z : Nat} (hz : 5 ≤ z) (eq : x^2 = z+4) : F x ^ 2 = G z := by
  have a : x^2-1 = z+3 := by omega
  have b : x^2-4 = z := by omega
  have c : x^2-9 = z-5 := by omega
  rw [ef,eg]
  rw [a,b,c,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,eq]

set_option maxHeartbeats 2200000 in
theorem expand {G : Nat → Nat} (eg : ∀ z, G z = (z+4)*(z+3)^2*z^2*(z-5)^2)
    {z : Nat} (hz : 5 ≤ z) :
    z^7 + (465*z^3 + 900*z^2) = G z + (42*z^5+44*z^4) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hz
  subst z
  rw [eg]
  rw [Nat.add_sub_cancel_left]
  grind only

set_option maxHeartbeats 2200000 in
theorem estimate {G : Nat → Nat} (eg : ∀ z, G z = (z+4)*(z+3)^2*z^2*(z-5)^2)
    {z : Nat} (hz : 4096 ≤ z) :
    G z + 42*z^5 ≤ z^7 ∧ z^7 ≤ G z + 43*z^5 ∧ 99*z^7 ≤ 100*G z := by
  have t := expand eg (show 5 ≤ z by omega)
  have i : z^2 ≤ z^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have j : 4096*z^3 ≤ z^4 := by
    rw [Nat.pow_succ z 3,Nat.mul_comm (z^3)]
    exact Nat.mul_le_mul_right _ hz
  have k : 4096*z^4 ≤ z^5 := by
    rw [Nat.pow_succ z 4,Nat.mul_comm (z^4)]
    exact Nat.mul_le_mul_right _ hz
  have m : 4096^2*z^5 ≤ z^7 := by
    have h := Nat.mul_le_mul_right (z^5) (Nat.pow_le_pow_left hz 2)
    rw [←Nat.pow_add] at h
    exact h
  omega

set_option maxHeartbeats 2200000 in
theorem away {G : Nat → Nat} (eg : ∀ z, G z = (z+4)*(z+3)^2*z^2*(z-5)^2)
    {a b z w : Nat}
    (ha : 0 < a) (ratio : 36*a ≤ 25*b)
    (hz : 4096 ≤ z) (hw : z ≤ w)
    (eq : a*G w = b*G z) : 51*z < 50*w := by
  obtain ⟨_,_,z₇⟩ := estimate eg hz
  obtain ⟨w₇,_,_⟩ := estimate eg (Nat.le_trans hz hw)
  apply Nat.lt_of_not_ge
  intro near
  have h : (99*b*50^7)*z^7 ≤ (100*a*51^7)*z^7 := by
    calc
      _ = (b*50^7)*(99*z^7) := by grind only
      _ ≤ (b*50^7)*(100*G z) := Nat.mul_le_mul_left _ z₇
      _ = 100*50^7*(b*G z) := by grind only
      _ = 100*50^7*(a*G w) := by rw [eq]
      _ = (100*a*50^7)*G w := by grind only
      _ ≤ (100*a*50^7)*w^7 := Nat.mul_le_mul_left _ (by omega)
      _ = (100*a)*(50*w)^7 := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ (100*a)*(51*z)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left near _)
      _ = _ := by rw [Nat.mul_pow,← Nat.mul_assoc]
  have l := Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by omega : 0 < z))
  omega

set_option maxHeartbeats 2200000 in
theorem strong {G : Nat → Nat} (eg : ∀ z, G z = (z+4)*(z+3)^2*z^2*(z-5)^2)
    {a b z w : Nat}
    (ha : 0 < a) (ratio : 36*a ≤ 25*b) (hb : b ≤ 3600)
    (hz : 4096 ≤ z) (hw : z ≤ w)
    (eq : a*G w = b*G z) :
    a*w^7 < b*z^7 ∧ z^5 ≤ 2*(b*z^7-a*w^7) ∧ (b*z^7-a*w^7) ≤ 154800*z^5 := by
  have z0 : 0 < z := by omega
  have near := Nat.pow_le_pow_left (Nat.le_of_lt (away eg ha ratio hz hw eq)) 2
  rw [Nat.mul_pow,Nat.mul_pow] at near
  have save : 87*z^2 ≤ 84*w^2 := by omega
  obtain ⟨lo,hi,_⟩ := estimate eg hz
  obtain ⟨_,whi,_⟩ := estimate eg (Nat.le_trans hz hw)
  have mid : 2*(G z*w^7)+z^7*z^5 ≤ 2*(G w*z^7) := by
    have t₁ : 2*(G z*w^7)+84*(z^5*w^7) ≤ 2*(z^7*w^7) := by
      have e := Nat.mul_le_mul_right (w^7) lo
      rw [Nat.add_mul, Nat.mul_assoc 42] at e
      omega
    have t₂ : 2*(z^7*w^7) ≤ 2*(G w*z^7)+86*(w^5*z^7) := by
      have e := Nat.mul_le_mul_right (z^7) whi
      rw [Nat.add_mul, Nat.mul_assoc 43, Nat.mul_comm (w^7) (z^7)] at e
      omega
    have t₃ : 87*(w^5*z^7) ≤ 84*(z^5*w^7) := by
      calc
        _ = (w^5*z^5)*(87*z^2) := by grind only
        _ ≤ (w^5*z^5)*(84*w^2) := Nat.mul_le_mul_left _ save
        _ = _ := by grind only
    have t₄ : z^7*z^5 ≤ w^5*z^7 := by
      rw [Nat.mul_comm (z^7)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _)
    omega
  have z₅ : 0 < z^5 := Nat.pow_pos z0
  have z₇ : 0 < z^7 := Nat.pow_pos z0
  have g0 : G z ≤ z^7 := by omega
  have fine : 2*(a*w^7*G z)+z^7*z^5 ≤ 2*(b*z^7*G z) := by
    calc
      _ ≤ 2*(a*w^7*G z)+a*(z^7*z^5) := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ ha) _
      _ = a*(2*(G z*w^7)+z^7*z^5) := by grind only
      _ ≤ a*(2*(G w*z^7)) := Nat.mul_le_mul_left _ mid
      _ = 2*((a*G w)*z^7) := by grind only
      _ = 2*(b*z^7*G z) := by rw [eq];grind only
  have pos := Nat.mul_pos z₇ z₅
  have strict := Nat.lt_of_mul_lt_mul_right (show a*w^7*G z < b*z^7*G z by omega)
  refine ⟨strict,?_,?_⟩
  · have e : (b*z^7-a*w^7)*G z = b*z^7*G z-a*w^7*G z := Nat.sub_mul _ _ _
    apply Nat.le_of_mul_le_mul_left _ z₇
    calc
      _ ≤ 2*((b*z^7-a*w^7)*G z) := by omega
      _ ≤ 2*((b*z^7-a*w^7)*z^7) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ g0)
      _ = _ := by grind only
  · have z₁ := Nat.mul_le_mul_left b hi
    have w₁ := Nat.mul_le_mul_left a (show G w ≤ w^7 from by
      have := (estimate eg (Nat.le_trans hz hw)).1
      omega)
    rw [Nat.mul_add,←eq, Nat.mul_left_comm b 43] at z₁
    have u := Nat.mul_le_mul_right (z^5) hb
    omega


theorem centers {x y E L : Nat} (ge : 16 ≤ E) (d : E*2 = L+1)
    (high : 2^E < x) (xy : x < y) (lt : y < 2*x) :
    4096 ≤ x^2-4 ∧ x^2-4 ≤ y^2-4 ∧ y^2-4 ≤ 8*(x^2-4) ∧
    x^2 ≤ 2*(x^2-4) ∧ 2^L ≤ x^2-4 := by
  have h := Nat.pow_le_pow_left (Nat.le_of_lt high) 2
  rw [←Nat.pow_mul,d,Nat.pow_succ] at h
  have lb : (2:Nat)^12 ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
  have cmp := Nat.pow_le_pow_left (Nat.le_of_lt xy) 2
  have c := Nat.pow_le_pow_left (Nat.le_of_lt lt) 2
  rw [Nat.mul_pow] at c
  omega

theorem map_relation {F : Nat → Nat} (ef : ∀ x, F x = x*(x^2-1)*(x^2-4)*(x^2-9))
    {G : Nat → Nat} (eg : ∀ z, G z = (z+4)*(z+3)^2*z^2*(z-5)^2)
    {a b x y : Nat} (hx : 4096 ≤ x^2-4) (hy : x^2-4 ≤ y^2-4)
    (eq : a*F y = b*F x) :
    a^2*G (y^2-4) = b^2*G (x^2-4) := by
  have h := congrArg (fun t => t^2) eq
  change (a*F y)^2 = (b*F x)^2 at h
  rw [Nat.mul_pow,Nat.mul_pow b,
    square ef eg (z:=y^2-4) (by omega) (by omega),
    square ef eg (z:=x^2-4) (by omega) (by omega)] at h
  exact h


set_option maxHeartbeats 2200000 in
theorem less_double {F : Nat → Nat} (ef : ∀ x, F x = x*(x^2-1)*(x^2-4)*(x^2-9))
    {a b x y : Nat} (ha : 0 < a) (hb : b ≤ 60) (hx : 4 ≤ x)
    (he : a*F y = b*F x) : y < 2*x := by
  apply Nat.lt_of_not_ge
  intro h
  have x₂ := Nat.pow_le_pow_left hx 2
  have pos : 0 < F x := by
    rw [ef]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have c := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow] at c
  have cmp : 128*F x ≤ F y := by
    rw [ef,ef]
    calc
      _ = 2*x*(4*(x^2-1))*(4*(x^2-4))*(4*(x^2-9)) := by grind only
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)) (by omega)
  have hi := Nat.le_trans cmp (Nat.le_mul_of_pos_left _ ha)
  rw [he] at hi
  exact Nat.not_le_of_lt (show b < 128 by omega) (Nat.le_of_mul_le_mul_right hi pos)

theorem scaled {a b p q : Nat} (_hq : 0 < q) (order : q ≤ p)
    (strict : a*p^7 < b*q^7) (g i : Nat) (hi : i ≤ 7) :
    b*(g*q)^i = a*(g*p)^i+(b*q^i-a*p^i)*g^i := by
  let j := 7-i
  have u : i+j=7 := Nat.add_sub_of_le hi
  have k := strict
  rw [←u,Nat.pow_add,Nat.pow_add, ← Nat.mul_assoc,← Nat.mul_assoc] at k
  have t : a*p^i < b*q^i := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order j)) k)
  have e : b*q^i = a*p^i+(b*q^i-a*p^i) := (Nat.add_sub_of_le (Nat.le_of_lt t)).symm
  rw [Nat.mul_pow,Nat.mul_pow g p, Nat.mul_left_comm b, Nat.mul_left_comm a, e,
    Nat.mul_add,Nat.mul_comm (g^i) (b*q^i-a*p^i),Nat.add_sub_cancel_left]

set_option maxHeartbeats 2200000 in
theorem raw {G : Nat → Nat} (eg : ∀ z, G z = (z+4)*(z+3)^2*z^2*(z-5)^2)
    {a b z w : Nat}
    (hz : 5 ≤ z) (hw : z ≤ w) (eq : a*G w = b*G z) :
    b*z^7+465*(b*z^3)+900*(b*z^2)+42*(a*w^5)+44*(a*w^4) =
    a*w^7+465*(a*w^3)+900*(a*w^2)+42*(b*z^5)+44*(b*z^4) := by
  have z₁ := congrArg (fun r => b*r) (expand eg hz)
  have w₁ := congrArg (fun r => a*r) (expand eg (Nat.le_trans hz hw))
  grind only

set_option maxHeartbeats 2200000 in
theorem quintic {G : Nat → Nat} (eg : ∀ z, G z = (z+4)*(z+3)^2*z^2*(z-5)^2)
    {a b p q g : Nat}
    (hg : 0 < g) (hq : 0 < q) (order : q ≤ p) (hz : 5 ≤ g*q)
    (strict : a*p^7 < b*q^7) (eq : a*G (g*p) = b*G (g*q)) :
    (b*q^7-a*p^7)*g^5+(465*(b*q^3-a*p^3)*g+900*(b*q^2-a*p^2)) =
     42*(b*q^5-a*p^5)*g^3+44*(b*q^4-a*p^4)*g^2 := by
  have e := raw eg hz (Nat.mul_le_mul_left g order) eq
  have s := scaled hq order strict g
  rw [s 7 (by decide),s 3 (by decide),s 2 (by decide),
    s 5 (by decide),s 4 (by decide)] at e
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hg : 0 < g^2)
  grind only


theorem diff_step {a b p q : Nat} (strict : a*p^7 < b*q^7) (order : q ≤ p) (i : Nat) (hi : i ≤ 7) :
    b*q^i = a*p^i+(b*q^i-a*p^i) ∧ 0 < (b*q^i-a*p^i) := by
  let j := 7-i
  have u : i+j=7 := Nat.add_sub_of_le hi
  have k := strict
  rw [←u,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc] at k
  have t : a*p^i < b*q^i := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order j)) k)
  exact ⟨(Nat.add_sub_of_le (Nat.le_of_lt t)).symm,Nat.sub_pos_of_lt t⟩

theorem seq {a b p q i U V W : Nat} (hp : 0 < p) (hpq : q ≤ p)
    (e₀ : b*q^i = a*p^i + U)
    (e₁ : b*q^(i+1) = a*p^(i+1) + V)
    (e₂ : b*q^(i+1+1) = a*p^(i+1+1) + W) :
    q*U ≤ 2*V := by
  rw [Nat.pow_succ,Nat.pow_succ, ← Nat.mul_assoc,← Nat.mul_assoc,e₀] at e₁
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,
      ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,e₀] at e₂
  have e : p*(q*U)+W = (p+q)*V := by grind
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ ≤ p*(q*U)+W := Nat.le_add_right _ _
    _ = _ := e
    _ ≤ (p+p)*V := Nat.mul_le_mul_right V (Nat.add_le_add_left hpq _)
    _ = _ := by grind only

theorem divisor {D B C A R g : Nat}
    (eq : D*g^5+(465*C*g+900*A) = 42*B*g^3+44*R*g^2) : g ∣ 900*A := by
  have e : g*(42*B*g^2+44*R*g) = g*(D*g^4+465*C) + 900*A := by grind only
  refine ⟨42*B*g^2+44*R*g-(D*g^4+465*C),?_⟩
  rw [Nat.mul_sub,e]
  omega


set_option maxHeartbeats 2200000 in
theorem rounding {q g D B C A R : Nat}
    (hg : 0 < g) (hq : 128 ≤ q) (ha : 0 < A)
    (ac : q*A ≤ 2*C) (cr : q*C ≤ 2*R) (rb : q*R ≤ 2*B)
    (eq : D*g^5+(465*C*g+900*A) = 42*B*g^3+44*R*g^2) :
    42*B < D*g^2 ∧ q*(D*g^2-42*B) < 3*D*g ∧ D*(g-1)^2 < 42*B := by
  have t₁ := Nat.le_trans (Nat.mul_le_mul_right A hq) ac
  have t₂ := Nat.le_trans (Nat.mul_le_mul_right C hq) cr
  have x : 465*C*g+900*A < 44*R*g^2 := by
    calc
      _ ≤ 465*C*g+900*A*g := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hg) _
      _ = (465*C+900*A)*g := by rw [Nat.add_mul]
      _ < 44*R*g := Nat.mul_lt_mul_of_pos_right (by omega) hg
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hg (by decide : 1 ≤ 2))
  have first : 42*B < D*g^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=g^3)
    rw [Nat.mul_assoc D,←Nat.pow_add]
    change 42*B*g^3 < D*g^5
    omega
  let e := D*g^2-42*B
  have identity : e+42*B = D*g^2 := Nat.sub_add_cancel (Nat.le_of_lt first)
  have le : e*g ≤ 44*R := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hg : 0 < g^2)
    have r : D*g^5 = e*g*g^2+42*B*g^3 := by
      calc
        _ = D*g^2*g^3 := by rw [Nat.mul_assoc,←Nat.pow_add]
        _ = _ := by rw [←identity];grind only
    omega
  have second : q*e < 3*D*g := by
    apply Nat.lt_of_mul_lt_mul_right (a:=g)
    calc
      _ = q*(e*g) := Nat.mul_assoc _ _ _
      _ ≤ q*(44*R) := Nat.mul_le_mul_left _ le
      _ = 44*(q*R) := Nat.mul_left_comm _ _ _
      _ < 3*(D*g^2) := by omega
      _ = _ := by grind only
  refine ⟨first,second,?_⟩
  have less : e < D*g := by
    have k := Nat.mul_le_mul_right e hq
    rw [Nat.mul_assoc] at second
    omega
  have t : (g-1)^2+g ≤ g^2 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hg)
    rw [Nat.succ_sub_one]
    have r : (u+1)^2 = u^2+(u+1)+u := by grind only
    change u^2+(u+1) ≤ (u+1)^2
    rw [r]
    exact Nat.le_add_right _ _
  have k := Nat.mul_le_mul_left D t
  rw [Nat.mul_add] at k
  omega

open Finset

theorem enough {E q : Nat} (e : 7 ≤ E) (large : 2^E < q) : 128 ≤ q :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) e) (Nat.le_of_lt large)

theorem ordered_squares {x y z w : Nat} (lx : 4 ≤ x) (xy : x < y)
    (e : z = x^2-4) (f : w = y^2-4) :
    z+4=x^2 ∧ w+4=y^2 ∧ z<w := by
  have h := Nat.pow_le_pow_left lx 2
  have h' := Nat.pow_lt_pow_left xy (by decide : 2 ≠ 0)
  omega

set_option maxHeartbeats 3600000 in
theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2.H4 := by
  intro height avoid m n large gap no
  obtain ⟨a,b,hr,ha,hb,eq⟩ := SevenTransfer.transfer gap no
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  have rows : ∀ t ∈ ratios, 36*t.1^2 ≤ 25*t.2^2 := by decide
  have rel : 36*a^2 ≤ 25*b^2 := rows (a,b) hr
  let F := fun x : Nat => x*(x^2-1)*(x^2-4)*(x^2-9)
  let G := fun z : Nat => (z+4)*(z+3)^2*z^2*(z-5)^2
  have ef : ∀ x, F x = x*(x^2-1)*(x^2-4)*(x^2-9) := fun _ => rfl
  have eg : ∀ z, G z = (z+4)*(z+3)^2*z^2*(z-5)^2 := fun _ => rfl
  let x := n+4
  let y := m+4
  have hx : 4 ≤ x := Nat.le_add_left _ _
  have high : 2^251840000 < x := Nat.lt_of_lt_of_le large (Nat.le_add_right _ _)
  have xy : x < y := Nat.add_lt_add_right (Nat.lt_of_lt_of_le
    (Nat.lt_add_of_pos_right (by decide : 0 < 7)) gap) _
  have lt := less_double ef ha hb hx eq
  obtain ⟨hz,zw,wmax,_,hi⟩ := centers (L:=503679999) (by decide) (by decide) high xy lt
  have fold := map_relation ef eg hz zw eq
  obtain ⟨strict,lo,up⟩ := strong eg (Nat.pow_pos ha) rel (Nat.pow_le_pow_left hb 2) hz zw fold
  let z := x^2-4
  let w := y^2-4
  let g := Nat.gcd z w
  let q := z/g
  let p := w/g
  have zp : 0 < z := Nat.lt_of_lt_of_le (by decide : 0 < 4096) hz
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ zp
  have cop : Nat.gcd q p = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left zp
  have ex : g*q = x^2-4 := Nat.mul_div_cancel' (Nat.gcd_dvd_left z w)
  have ey : g*p = y^2-4 := Nat.mul_div_cancel' (Nat.gcd_dvd_right z w)
  obtain ⟨sq,sp,ord⟩ := ordered_squares hx xy ex ey
  have qp : q < p := Nat.lt_of_mul_lt_mul_left ord
  rw [←ex,←ey] at zw wmax fold strict lo up
  rw [←ex] at hz hi
  have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by
    have non := Nat.lt_of_lt_of_le (by decide : 0 < 4096) hz
    rw [h,Nat.mul_zero] at non
    exact Nat.lt_irrefl _ non)
  obtain ⟨h₁,h₂⟩ := height a b hr g p q hg hq cop hz zw wmax hi fold
  obtain ⟨above,u,v⟩ := NarrowStrip.primitive_scale hg strict lo up
  have d0 := Nat.sub_pos_of_lt above
  obtain ⟨big,better,bound⟩ := NarrowStrip.strip hi h₁ h₂ d0 u v
  have le := Nat.le_of_lt qp
  have hp := Nat.lt_trans hq qp
  have h128 : 128 ≤ q := enough (E:=359423750) (by decide) big
  have e := quintic eg hg hq le (Nat.le_trans (by decide : 5 ≤ 4096) hz) above fold
  have div := divisor e
  obtain ⟨e₂,h₂'⟩ := diff_step above le 2 (by decide)
  have e₃ := (diff_step above le 3 (by decide)).1
  have e₄ := (diff_step above le 4 (by decide)).1
  have e₅ := (diff_step above le 5 (by decide)).1
  obtain ⟨upper_sq,tight,below⟩ := rounding hg h128 h₂'
    (seq hp le e₂ e₃ e₄) (seq hp le e₃ e₄ e₅)
    (seq hp le e₄ e₅ (diff_step above le 6 (by decide)).1) e
  exact avoid a b hr p q cop qp big d0 better bound g hg div below upper_sq tight x y sq sp

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2
