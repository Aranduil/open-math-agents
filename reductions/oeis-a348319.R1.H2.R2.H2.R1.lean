import OMAReductions.R_oeis_a348319_R1_H2_R2

-- Reduction oeis-a348319.R1.H2.R2.H2.R1 of step oeis-a348319.R1.H2.R2.H2
-- Credit: @Zihanbubu
-- Source: https://oeis.org/A348319, Simmons' conjecture, sixth powers.

namespace OMA.R_oeis_a348319_R1_H2_R2_H2_R1

open OMA.S_oeis_a348319

/-- The outer r digits alone pin down the base in its residue class.
The lower endpoint is computable from the suffix and the power length. -/
def H1 : Prop := ∀ m r D : ℕ, 1 < m → 10*m ≤ (10^r)^2 → r ≤ D →
    (Nat.digits 10 (m^6)).length = D →
    (Nat.digits 10 (m^6)).take r = (Nat.digits 10 (m^6)).reverse.take r →
    let u := m % 10^r
    let A := Nat.ofDigits 10 (Nat.digitsAppend 10 r (u^6 % 10^r)).reverse
    m = sInf {v : ℕ | v % 10^r = u ∧ A*10^(D-r) ≤ v^6}

/-- Open partial match test on one threshold crossing per suffix.
For each r the list before filtering has at most 12r times 10^r entries.
Only the outer 4r places are tested at each end. -/
def H2 : Prop := ∀ r D u : ℕ, 0 < r → r ≤ D → D ≤ 12*r → u < 10^r →
    let A := Nat.ofDigits 10 (Nat.digitsAppend 10 r (u^6 % 10^r)).reverse
    let v := sInf {v : ℕ | v % 10^r = u ∧ A*10^(D-r) ≤ v^6}
    1 < v → (Nat.digits 10 v).length / 2 + 1 = r →
    (Nat.digits 10 (v^6)).length = D →
    (Nat.digits 10 (v^6)).take (4*r) ≠ (Nat.digits 10 (v^6)).reverse.take (4*r)

theorem reflect (n r D : ℕ) (hr : r ≤ D) (hd : (Nat.digits 10 n).length = D)
    (matchEnds : (Nat.digits 10 n).take r = (Nat.digits 10 n).reverse.take r) :
    n / 10^(D-r) = Nat.ofDigits 10 (Nat.digitsAppend 10 r (n%10^r)).reverse := by
  subst D
  have ten : 1 < (10:ℕ) := by decide
  have pad : Nat.digitsAppend 10 r (n%10^r) = (Nat.digits 10 n).take r := by
    rw [Nat.self_mod_pow_eq_ofDigits_take r n ten]
    exact (Nat.setInvOn_digitsAppend_ofDigits ten r).1
      (x := (Nat.digits 10 n).take r) ⟨List.length_take_of_le hr,
        fun _ hi => Nat.digits_lt_base ten (List.mem_of_mem_take hi)⟩
  rw [Nat.self_div_pow_eq_ofDigits_drop _ n ten, pad, matchEnds, List.reverse_take,
    List.reverse_reverse, List.length_reverse]

theorem gap (m v r D : ℕ) (hm : 1 < m) (size : 10*m ≤ (10^r)^2)
    (hr : r ≤ D) (hd : (Nat.digits 10 (m^6)).length = D)
    (lt : v < m) (h : v%10^r = m%10^r) :
    v^6 + 10^(D-r) ≤ m^6 := by
  have width : 10^(D-r) ≤ 10^r * m^5 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (10:ℕ)^r by positivity)
    calc
      _ = 10^D := by rw [← pow_add, Nat.sub_add_cancel hr]
      _ ≤ 10*m^6 := by
        rw [← hd]
        exact Nat.base_pow_length_digits_le 10 (m^6) (by decide) (by positivity)
      _ = 10*m*m^5 := by ring
      _ ≤ (10^r)^2 * m^5 := Nat.mul_le_mul_right _ size
      _ = _ := by ring
  have jump : v+10^r ≤ m := by
    have e := Nat.mod_add_div m (10^r)
    have f := Nat.mod_add_div v (10^r)
    have small : v/10^r < m/10^r := by
      by_contra! hh
      have := Nat.mul_le_mul_left (10^r) hh
      omega
    have t := Nat.mul_le_mul_left (10^r) (show v/10^r+1 ≤ m/10^r from small)
    rw [Nat.mul_succ] at t
    omega
  calc
    _ ≤ v*m^5 + 10^r*m^5 := by
      rw [show v^6=v*v^5 by ring]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt.le _)) width
    _ = (v + 10^r)*m^5 := by ring
    _ ≤ m*m^5 := Nat.mul_le_mul_right _ jump
    _ = _ := by ring

theorem pin : H1 := by
  intro m r D hm size hr hd hp
  have e := reflect (m^6) r D hr hd hp
  rw [Nat.pow_mod m 6 (10^r)] at e
  dsimp only
  rw [← e]
  let U := {v : ℕ | v%10^r = m%10^r ∧ (m^6 / 10^(D-r))*10^(D-r) ≤ v^6}
  have good : m ∈ U := ⟨rfl,Nat.div_mul_le_self _ _⟩
  refine le_antisymm ?_ (Nat.sInf_le good)
  change m ≤ sInf U
  by_contra! lt
  have a : sInf U ∈ U := Nat.sInf_mem ⟨_,good⟩
  have lower : (m^6 / 10^(D-r))*10^(D-r) ≤ (sInf U)^6 := a.2
  have b := gap m _ r D hm size hr hd lt a.1
  have t := Nat.mod_lt (m^6) (show 0 < (10:ℕ)^(D-r) by positivity)
  have f := Nat.mod_add_div (m^6) (10^(D-r))
  rw [mul_comm (10^(D-r))] at f
  omega

theorem main : H1 → H2 → OMA.R_oeis_a348319_R1_H2_R2.H2 := by
  intro pinDown sparse m hm hp
  unfold IsDecimalPalindrome at hp
  let d := (Nat.digits 10 m).length
  let r := d / 2 + 1
  let D := (Nat.digits 10 (m^6)).length
  have ten : 1 < (10:ℕ) := by decide
  have md : m < 10^d := Nat.lt_base_pow_length_digits ten
  have pd : 0 < d := (Nat.lt_digits_length_iff ten m).mpr (by simp; omega)
  have hd : d ≤ D := by
    apply (Nat.digits_length_le_iff ten m).mpr
    exact lt_of_le_of_lt (Nat.le_self_pow (by decide : 6 ≠ 0) m)
      (Nat.lt_base_pow_length_digits ten (m := m^6))
  have rd : r ≤ D := by unfold r; omega
  have size : 10*m ≤ (10^r)^2 := by
    calc
      _ ≤ 10*10^d := Nat.mul_le_mul_left _ md.le
      _ = 10^(d+1) := by rw [pow_succ']
      _ ≤ 10^(r*2) := Nat.pow_le_pow_right (show 0 < 10 by decide) (by unfold r; omega)
      _ = _ := pow_mul _ _ _
  have top : D ≤ 12*r := by
    apply (Nat.digits_length_le_iff ten (m^6)).mpr
    calc
      _ < (10^d)^6 := Nat.pow_lt_pow_left md (by decide)
      _ = 10^(d*6) := (pow_mul _ _ _).symm
      _ ≤ 10^(12*r) := Nat.pow_le_pow_right (show 0 < 10 by decide) (by unfold r; omega)
  have e := pinDown m r D hm size rd rfl (congrArg (List.take r) hp)
  have f := sparse r D (m%10^r) (by unfold r; omega) rd top
    (Nat.mod_lt _ (by positivity))
  dsimp only at e f
  rw [← e] at f
  exact f hm rfl rfl (congrArg (List.take (4*r)) hp)

end OMA.R_oeis_a348319_R1_H2_R2_H2_R1
