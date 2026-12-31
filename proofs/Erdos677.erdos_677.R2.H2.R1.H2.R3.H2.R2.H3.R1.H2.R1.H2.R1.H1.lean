import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1_H2_R1

-- Credit: @KoukiHama
/-!
# Keeping the derivative in the conversion from dyadic distance

Apply the elementary tangent inequality on each side of the seventh
root. On the lower side its slope is already at least 7*p^6 after
rescaling. On the upper side separate the remote case, and use the
lower endpoint of the short interval in the remaining slope estimate.
All comparisons use natural numbers.
-/
namespace PureWindow

theorem slope (n y z : Nat) :
    y^(n+1)+(n+1)*y^n*z ≤ (y+z)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have f := Nat.mul_le_mul_right y ih
    have g := Nat.mul_le_mul_right z (Nat.pow_le_pow_left (Nat.le_add_right y z) (n+1))
    rw [Nat.add_mul] at f
    rw [Nat.pow_succ y (n+1),Nat.pow_succ (y+z) (n+1),Nat.mul_add _ y z]
    rw [Nat.succ_mul (n+1),Nat.add_mul ((n+1)*y^(n+1))]
    rw [show (n+1)*y^(n+1)*z=(n+1)*y^n*z*y by rw [Nat.pow_succ];ring]
    omega

theorem min_step {x y z : Nat} (eq : x = y+z) :
    x^6*z ≤ x^7-y^7 ∧ 7*y^6*z ≤ x^7-y^7 := by
  have h : y ≤ x := by rw [eq];exact Nat.le_add_right _ _
  have s := Nat.mul_le_mul_right y (Nat.pow_le_pow_left h 6)
  have e : x^7=x^6*y+x^6*z := by rw [←Nat.mul_add,←eq,Nat.pow_succ x 6]
  have g : y^7+7*y^6*z ≤ x^7 := by rw [eq];exact slope 6 _ _
  rw [←Nat.pow_succ] at s
  change y^7 ≤ x^6*y at s
  omega

theorem enough_right {x y q S : Nat} (small : S ≤ x) (pos : 0 < q) (hx : 0 < x)
    (big : S < 29300000000*q*(x-y)) :
    x^6*S < 2^32*q*(x^7-y^7) := by
  let z := x-y
  have yx : y ≤ x := by
    apply Nat.le_of_not_gt
    intro lt
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt),Nat.mul_zero] at big
    omega
  obtain ⟨one,two⟩ := min_step (show x=y+z by unfold z;omega)
  by_cases far : 512*z > x
  · have hq : z ≤ q*z := Nat.le_mul_of_pos_left _ pos
    have r : S < 2^32*q*z := by rw [Nat.mul_assoc];omega
    calc
      _ < x^6*(2^32*q*z) := Nat.mul_lt_mul_of_pos_left r (Nat.pow_pos hx)
      _ = 2^32*q*(x^6*z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ one
  · have f : 511*x ≤ 512*y := by unfold z at far;omega
    have g := Nat.pow_le_pow_left f 6
    rw [Nat.mul_pow,Nat.mul_pow] at g
    have c : 512^6*S < (7*511^6)*(2^32*q*z) := by
      rw [Nat.mul_assoc 29300000000] at big
      rw [Nat.mul_assoc (2^32)]
      unfold z
      omega
    apply Nat.lt_of_mul_lt_mul_left (a:=512^6)
    calc
      _ = x^6*(512^6*S) := by ring
      _ < x^6*((7*511^6)*(2^32*q*z)) := Nat.mul_lt_mul_of_pos_left c (Nat.pow_pos hx)
      _ = (511^6*x^6)*(7*(2^32*q*z)) := by ring
      _ ≤ (512^6*y^6)*(7*(2^32*q*z)) := Nat.mul_le_mul_right _ g
      _ = 512^6*(2^32*q*(7*y^6*z)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ two)

theorem no_cancel {a p S D q E : Nat} (ha : 0 < a) (_hs : 0 < S)
    (cost : (p*S)^6*S < 2^32*q*E) (low : a*E ≤ D*S^7) :
    a*p^6 < 2^32*q*D := by
  apply Nat.lt_of_mul_lt_mul_right (a:=S^7)
  calc
    _ = a*((p*S)^6*S) := by rw [Nat.mul_pow,Nat.pow_succ S 6]; ring
    _ < a*(2^32*q*E) := Nat.mul_lt_mul_of_pos_left cost ha
    _ = 2^32*q*(a*E) := by ring
    _ ≤ 2^32*q*(D*S^7) := Nat.mul_le_mul_left _ low
    _ = _ := by ring

set_option maxHeartbeats 2300000 in
theorem pure {S a b t p q : Nat} (ha : 0 < a) (hb : 0 < b) (hs : 0 < S)
    (lo : a*t^7 ≤ b*S^7) (hi : b*S^7 < a*(t+1)^7)
    (pos : 0 < q) (short : 2^40*(q*q) ≤ S)
    (sep : S < 28500000000*q*(q*t-p*S) ∨ S < 28500000000*q*(p*S-q*t)) :
    a*p^6 < 2^32*q*((a*p^7-b*q^7)+(b*q^7-a*p^7)) := by
  by_cases hp : p=0
  · subst p
    change 0 < 2^32*q*((0-b*q^7)+(b*q^7-0))
    rw [Nat.zero_sub,Nat.zero_add,Nat.sub_zero]
    exact Nat.mul_pos (Nat.mul_pos (by decide) pos) (Nat.mul_pos hb (Nat.pow_pos pos))
  have pp : 0 < p := Nat.pos_of_ne_zero hp
  have xp := Nat.mul_pos pp hs
  let D := (a*p^7-b*q^7)+(b*q^7-a*p^7)
  have dl : a*(p*S)^7 ≤ b*q^7*S^7 + D*S^7 := by
    rw [Nat.mul_pow,Nat.mul_assoc b]
    unfold D
    have t : a*p^7 ≤ b*q^7+((a*p^7-b*q^7)+(b*q^7-a*p^7)) := by omega
    have c := Nat.mul_le_mul_right (S^7) t
    rw [Nat.add_mul,Nat.mul_assoc a,Nat.mul_assoc b] at c
    exact c
  have dr : b*q^7*S^7 ≤ a*(p*S)^7 + D*S^7 := by
    rw [Nat.mul_pow]
    unfold D
    have t : b*q^7 ≤ a*p^7+((a*p^7-b*q^7)+(b*q^7-a*p^7)) := by omega
    have c := Nat.mul_le_mul_right (S^7) t
    rw [Nat.add_mul,Nat.mul_assoc a] at c
    exact c
  rcases sep with left|right
  · have l : a*(q*t)^7 ≤ b*q^7*S^7 := by
      rw [Nat.mul_pow]
      exact Nat.le_trans (Nat.le_of_eq (by ring : a*(q^7*t^7)=q^7*(a*t^7)))
        (Nat.le_trans (Nat.mul_le_mul_left _ lo) (Nat.le_of_eq (by ring)))
    have gt : p*S ≤ q*t := by
      apply Nat.le_of_not_gt
      intro ne
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt ne), Nat.mul_zero] at left
      omega
    let z := q*t-p*S
    have low : a*((q*t)^7-(p*S)^7) ≤ D*S^7 := by rw [Nat.mul_sub];omega
    have slope := (min_step (show q*t=p*S+z by unfold z;omega)).2
    apply no_cancel ha hs _ low
    have c : S < 7*2^32*q*z := by rw [Nat.mul_assoc 28500000000] at left;rw [Nat.mul_assoc];unfold z;omega
    calc
      _ < (p*S)^6*(7*2^32*q*z) := Nat.mul_lt_mul_of_pos_left c (Nat.pow_pos xp)
      _ = 2^32*q*(7*(p*S)^6*z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ slope
  · have r : b*q^7*S^7 ≤ a*(q*(t+1))^7 := by
      rw [Nat.mul_pow]
      exact Nat.le_trans (Nat.le_of_eq (by ring : b*q^7*S^7=q^7*(b*S^7)))
        (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hi)) (Nat.le_of_eq (by ring)))
    have low : a*((p*S)^7-(q*(t+1))^7) ≤ D*S^7 := by rw [Nat.mul_sub];omega
    apply no_cancel ha hs _ low
    apply enough_right (Nat.le_mul_of_pos_left _ pp) pos xp
    have u : p*S-q*t ≤ p*S-q*(t+1)+q := by rw [Nat.mul_succ];omega
    have v := Nat.mul_le_mul_left q u
    rw [Nat.mul_add q] at v
    rw [Nat.mul_assoc] at right
    rw [Nat.mul_assoc]
    omega
end PureWindow

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro S a b t p q ha hb hs lo hi pos cut sep
  exact PureWindow.pure ha hb hs lo hi pos cut sep
