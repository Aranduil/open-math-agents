import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H4.R2.H2.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H4.R2.H2
-- Credit: @KoukiHama

/-!
# An explicit far threshold and a single finite set of denominators

Write D = b^2 q^7 - a^2 p^7. Below the slope and with p > q, the
distance to (b^2/a^2)^(1/7) is at most D/q^7. Thus the effective
Roth bound with exponent 5/2 implies D^2 > q^9 for large enough q.

The first input is only this one-sided integer consequence, for the
twenty-two slopes in question. For the threshold see Theorems.roth_effective
in lsernau/abc-lean, 6b1a33c1a329, src/Theorems/Roth.lean. Take d = 7 and
t = 1. The coefficient sum is at most 3601, and 1 + log 3601 is at most
14 log 2. That external project is not imported or assumed by the kernel.
The proof here is an implication with both inputs explicit.

For each remaining q one takes just two integer roots to recover p and g
and tests the shifted squares. The upper limit is finite but enormous.
The second input remains open. No exhaustive search to this limit is claimed.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1

def H1 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  let L : Nat := 14 * 2^332041393326771929088000
  ∀ a b, (a,b) ∈ ratios → ∀ p q : Nat, Nat.gcd q p = 1 → q < p →
    2^L ≤ q → a^2*p^7 < b^2*q^7 → q^9 ≤ (b^2*q^7-a^2*p^7)^2

def H2 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  let L : Nat := 14 * 2^332041393326771929088000
  ∀ a b, (a,b) ∈ ratios → ∀ q : Nat, 2^359423750 < q → q < 2^L →
    let p := Nat.nthRoot 7 (b^2*q^7 / a^2)
    let D := b^2*q^7-a^2*p^7
    let T := 42*(b^2*q^5-a^2*p^5)
    let g := Nat.sqrt (T/D)+1
    Nat.gcd q p = 1 → q < p → 0 < D →
    q^4339159 < D^1033800 → D^577500 < q^2426541 →
    g ∣ 900*(b^2*q^2-a^2*p^2) → D*(g-1)^2 < T → T < D*g^2 →
    q*(D*g^2-T) < 3*D*g → (Nat.sqrt (g*q+4))^2 = g*q+4 →
    (Nat.sqrt (g*p+4))^2 ≠ g*p+4

theorem tight_square {q D : Nat} (hq : 0 < q) (rare : D^577500 < q^2426541) :
    D^2 < q^9 := by
  apply Nat.lt_of_not_ge
  intro contra
  have a := Nat.pow_le_pow_left contra 288750
  rw [←Nat.pow_mul,←Nat.pow_mul] at a
  have b := Nat.pow_le_pow_right hq (by decide : 2426541 ≤ 9*288750)
  exact Nat.not_le_of_lt rare (Nat.le_trans b a)

theorem smaller {q D : Nat} (hq : 0 < q) (rare : D^2 < q^9) : D < q^6 := by
  apply Nat.lt_of_not_ge
  intro h
  have a := Nat.pow_le_pow_left h 2
  rw [←Nat.pow_mul] at a
  exact Nat.not_le_of_lt rare (Nat.le_trans (Nat.pow_le_pow_right hq (by decide)) a)

theorem numerator {a b p q : Nat} (ha : 0 < a) (qp : q < p)
    (above : a*p^7 < b*q^7) (nd : b*q^7-a*p^7 < q^6) :
    Nat.nthRoot 7 (b*q^7/a) = p := by
  apply Nat.nthRoot_eq_of_le_of_lt
  · apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_comm]
    exact Nat.le_of_lt above
  · apply (Nat.div_lt_iff_lt_mul ha).mpr
    have e := Nat.add_sub_of_le (Nat.le_of_lt above)
    have h : b*q^7 < a*p^7+q^6 := by omega
    have d : q^6 ≤ a*p^6 := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt qp) 6)
      (Nat.le_mul_of_pos_left _ ha)
    calc
      _ < a*p^7+q^6 := h
      _ ≤ a*p^7+a*p^6 := Nat.add_le_add_left d _
      _ = a*((p+1)*p^6) := by ring
      _ ≤ a*((p+1)*(p+1)^6) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
      _ = _ := by ring

theorem recover {D T g : Nat} (hD : 0 < D) (hg : 0 < g)
    (h₁ : D*(g-1)^2 < T) (h₂ : T < D*g^2) : Nat.sqrt (T/D)+1 = g := by
  have e : g-1 = Nat.sqrt (T/D) := by
    apply Nat.eq_sqrt'.mpr
    constructor
    · apply (Nat.le_div_iff_mul_le hD).mpr
      rw [Nat.mul_comm]
      exact Nat.le_of_lt h₁
    · rw [Nat.sub_add_cancel hg]
      apply (Nat.div_lt_iff_lt_mul hD).mpr
      rw [Nat.mul_comm]
      exact h₂
  rw [←e,Nat.sub_add_cancel hg]

theorem test_square {x y : Nat} (h : x = y^2) : (Nat.sqrt x)^2 = x := by
  rw [h, Nat.pow_two y,Nat.sqrt_eq, Nat.pow_two]

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2.H2 := by
  intro far check a b hr p q cop qp big
  dsimp only
  intro hd better bound g hg div low high tight x y sx sy
  have hpos : ∀ t ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)), 0 < t.1^2 := by decide
  have ha : 0 < a^2 := hpos (a,b) hr
  have hq := Nat.lt_of_le_of_lt (Nat.zero_le _) big
  have d := tight_square hq bound
  have h := Nat.lt_of_sub_pos hd
  have up := Nat.lt_of_not_ge (fun hh => Nat.not_le_of_lt d (far a b hr p q cop qp hh h))
  have ep := numerator ha qp h (smaller hq d)
  have eg := recover hd hg low high
  have c := check a b hr q big up
  dsimp only at c
  rw [ep,eg] at c
  exact c cop qp hd better bound div low high tight (test_square sx) (test_square sy)

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1
