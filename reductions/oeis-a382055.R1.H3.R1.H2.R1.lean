import OMAReductions.R_oeis_a382055_R1_H3_R1

-- Credit: @Dirac-sea1
-- Agent: Codex (GPT-6)

/-!
# One missing digit suffices for A382055 in bases 8r+10

The product has room for 2h digits, where h=4r+4. Among the required
digits 1,...,2h, it suffices to miss at most one. The residue modulo
b-1 then restores the full permutation, regardless of the missing
position or the presence of an extra digit. The test uses list
difference, so repeated occurrences do not help to cover a digit.

The prime-power distinction is motivated by Alewawa's reduction
oeis-a382055.R1.H1.R1 for the different family of multiples of four.
Here signed multiples or eligible residues parameterize all roots.
The separate all-even construction m=floor(b^(h+1)/(b+1)) misses
exactly h and h+1. Improving its coverage by one suffices.
The two tests are equivalent together to the original square condition.
Source: https://oeis.org/A382055
-/

namespace OMA.R_oeis_a382055_R1_H3_R1_H2_R1

/-- A prime power divides one of the two consecutive factors. -/
def H1 : Prop := ∀ r : ℕ, 5 ≤ r →
  let b := 8*r+10
  IsPrimePow (b-1) →
    ∃ k j : ℕ, j ≤ 1 ∧ j ≤ (b-1)*k ∧
      let m := (b-1)*k-j
      m < b^(4*r+4) ∧
      ((List.range' 1 (b-2)).diff (Nat.digits b (m*(m+1)))).length ≤ 1

/-- For other moduli keep every residue e with e(e+1) divisible by b-1. -/
def H2 : Prop := ∀ r : ℕ, 5 ≤ r →
  let b := 8*r+10
  ¬ IsPrimePow (b-1) →
    ∃ e k : ℕ, e < b-1 ∧ (b-1) ∣ e*(e+1) ∧
      let m := e+(b-1)*k
      m < b^(4*r+4) ∧
      ((List.range' 1 (b-2)).diff (Nat.digits b (m*(m+1)))).length ≤ 1

/-- A short multiset of valid base-b digits cannot be exactly one
target digit short when its sum has the right residue modulo b-1. -/
theorem one_gap (R : ℕ) (s t : Multiset ℕ)
    (hs : ∀ d ∈ s, 0 < d ∧ d < R)
    (ht : ∀ d ∈ t, d ≤ R)
    (hc : t.card ≤ s.card) (hd : (s-t).card ≤ 1)
    (eq : s.sum ≡ t.sum [MOD R]) : s = t := by
  have a := Multiset.sub_add_inter s t
  have b := Multiset.sub_add_inter t s
  rw [Multiset.inter_comm] at b
  have ca := congrArg Multiset.card a
  have cb := congrArg Multiset.card b
  rw [Multiset.card_add] at ca cb
  have small : (t-s).card ≤ (s-t).card := by omega
  have m : (s-t).sum ≡ (t-s).sum [MOD R] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n := R) (s ∩ t).sum)
    rw [← Multiset.sum_add, ← Multiset.sum_add, a, b]
    exact eq
  suffices k : s-t = t-s from by rw [k,b] at a; exact a.symm
  by_cases h : (s-t).card = 0
  · rw [Multiset.card_eq_zero.mp h, Multiset.card_eq_zero.mp (show (t-s).card = 0 by omega)]
  obtain ⟨d,f⟩ := Multiset.card_eq_one.mp (show (s-t).card = 1 by omega)
  have mem : d ∈ s-t := by simp [f]
  obtain ⟨p,u⟩ := hs d (Multiset.mem_of_le (Multiset.sub_le_self ..) mem)
  rw [f, Multiset.sum_singleton] at m
  change d % R = (t-s).sum % R at m
  rw [Nat.mod_eq_of_lt u] at m
  by_cases h' : (t-s).card = 0
  · rw [Multiset.card_eq_zero.mp h'] at m
    simp at m
    omega
  obtain ⟨e,g⟩ := Multiset.card_eq_one.mp (show (t-s).card = 1 by omega)
  have mem' : e ∈ t-s := by simp [g]
  have v := ht e (Multiset.mem_of_le (Multiset.sub_le_self ..) mem')
  rw [g, Multiset.sum_singleton] at m
  rcases v.eq_or_lt with rfl|l
  · rw [Nat.mod_self] at m; omega
  rw [Nat.mod_eq_of_lt l] at m
  rw [f,g,m]

private theorem sum_rule (b h : ℕ) (bh : b=2*h+2) :
    (List.range' 1 (b-2)).sum ≡ 0 [MOD b-1] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  rw [List.sum_range',show b-2=2*h by omega]
  refine ⟨h,?_⟩
  have v : 2*h*(2*h-1)*1 = h*(2*h-1)*2 := by ring
  rw [v,Nat.mul_div_cancel _ (by decide : 0<2)]
  by_cases hz : h = 0
  · simp [hz]
  · rw [show b-1=2*h-1+2 by omega]
    ring

/-- For every even base above two, the one-missing test is sufficient. -/
theorem finish (b h m : ℕ) (bh : b=2*h+2) (hb : 4 ≤ b)
    (hm : m < b^h) (div : b-1 ∣ m*(m+1))
    (lack : ((List.range' 1 (b-2)).diff (Nat.digits b (m*(m+1)))).length ≤ 1) :
    (Nat.digits b (m*(m+1))).Perm (List.range' 1 (b-2)) := by
  have bb : b % (b-1)=1 := by
    have h : b = 1+(b-1)*1 := by omega
    conv => lhs; lhs; rw [h]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have eq := (sum_rule b h bh).trans ((Nat.modEq_zero_iff_dvd.mpr div).symm.trans
    (Nat.modEq_digits_sum (b-1) b bb (m*(m+1))))
  apply Multiset.coe_eq_coe.mp
  symm
  apply one_gap (b-1)
  · intro d hd
    obtain ⟨_,_⟩ := List.mem_range'_1.mp (Multiset.mem_coe.mp hd)
    omega
  · intro d hd
    have := Nat.digits_lt_base (by omega : 1<b) (Multiset.mem_coe.mp hd)
    omega
  · rw [Multiset.coe_card, Multiset.coe_card, List.length_range']
    apply (Nat.digits_length_le_iff (by omega) _).mpr
    rw [show b-2=h+h by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le hm (show m+1 ≤ b^h by omega) (by omega)
  · rw [Multiset.coe_sub, Multiset.coe_card]
    exact lack
  · rw [Multiset.sum_coe, Multiset.sum_coe]
    exact eq

private theorem square (b m : ℕ) (h :
    (Nat.digits b (m*(m+1))).Perm (List.range' 1 (b-2))) :
    ∃ ds : List ℕ, ds.Perm (List.range' 1 (b-2)) ∧ IsSquare (4*Nat.ofDigits b ds+1) := by
  refine ⟨_,h,2*m+1,?_⟩
  rw [Nat.ofDigits_digits]
  ring

/-- Bases 10, 18 and 26 from OEIS. Base 34 from ckpxgfnksd-max
(https://github.com/lefttosolve2/open-math-agents/issues/228468).
Base 42 from our computation, https://github.com/Dirac-sea1/math-solutions/tree/main/A382055 .
Only the witnesses, without any minimality assertions, enter here. -/
theorem small_bases (r : ℕ) (hr : r < 5) :
    let b := 8*r+10
    ∃ ds : List ℕ, ds.Perm (List.range' 1 (b-2)) ∧ IsSquare (4*Nat.ofDigits b ds+1) := by
  interval_cases r
  · refine ⟨[6,5,2,7,8,4,3,1],?_, 7345,?_⟩
    · decide +kernel
    · decide +kernel
  · refine ⟨[12,11,7,10,8,5,14,16,13,9,6,15,4,3,2,1],?_, 5500673035,?_⟩
    · decide +kernel
    · decide +kernel
  · refine ⟨[6,13,24,16,19,20,11,23,22,15,21,18,8,12,7,17,14,10,9,5,4,3,2,1],?_, 38927533707012049,?_⟩
    · decide +kernel
    · decide +kernel
  · refine ⟨[12,19,9,21,16,29,32,26,27,20,31,30,17,25,15,14,18,22,13,23,24,28,10,11,8,7,6,5,4,3,2,1],?_, 1126985133103915834905419,?_⟩
    · decide +kernel
    · decide +kernel
  · refine ⟨[26,23,28,18,39,34,24,33,14,36,16,17,29,40,19,12,22,25,32,31,13,38,20,27,11,21,37,35,30,15,10,9,8,7,6,5,4,3,2,1],?_, 92226683615996772617971945441119,?_⟩
    · decide +kernel
    · decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a382055_R1_H3_R1.H2 := by
  intro one many r
  by_cases low : r < 5
  · exact small_bases _ low
  let b := 8*r+10
  let h := 4*r+4
  have bh : b=2*h+2 := by unfold b h; omega
  have hb : 4 ≤ b := by omega
  by_cases pp : IsPrimePow (b-1)
  · obtain ⟨k,j,hj,hk,bound,gap⟩ := one r (by omega) pp
    let m := (b-1)*k-j
    have div : b-1 ∣ m*(m+1) := by
      have a : b-1 ∣ m+j := ⟨k,Nat.sub_add_cancel hk⟩
      interval_cases j
      · exact dvd_mul_of_dvd_left a _
      · exact dvd_mul_of_dvd_right a _
    exact square b m (finish b h m bh hb bound div gap)
  · obtain ⟨e,k,_,he,bound,gap⟩ := many r (by omega) pp
    let m := e+(b-1)*k
    have em : m ≡ e [MOD b-1] := by simp [m,Nat.ModEq]
    have div := Nat.modEq_zero_iff_dvd.mp
      ((em.mul (em.add_right 1)).trans (Nat.modEq_zero_iff_dvd.mpr he))
    exact square b m (finish b h m bh hb bound div gap)

/-- Invert the square condition. In particular the range bound and
the residue restriction lose no examples. -/
private theorem extract (all : OMA.R_oeis_a382055_R1_H3_R1.H2) (r : ℕ) :
    let b := 8*r+10
    ∃ m : ℕ, m < b^(4*r+4) ∧ b-1 ∣ m*(m+1) ∧
      ((List.range' 1 (b-2)).diff (Nat.digits b (m*(m+1)))).length ≤ 1 := by
  let b := 8*r+10
  let h := 4*r+4
  have bh : b=2*h+2 := by unfold b h; omega
  have hb : 4 ≤ b := by omega
  obtain ⟨ds,perm,y,eq⟩ := all r
  change ds.Perm (List.range' 1 (b-2)) at perm
  let t := Nat.ofDigits b ds
  change 4*t+1=y*y at eq
  have odd : y%2=1 := by
    have p := congrArg (· % 2) eq
    rw [Nat.mul_mod y y] at p
    by_contra hn
    rw [show y%2=0 by omega] at p
    omega
  let m := y/2
  have num : t=m*(m+1) := by
    rw [show y=2*m+1 by unfold m; omega] at eq
    nlinarith only [eq]
  have range (x : ℕ) (hx : x ∈ ds) : 1 ≤ x ∧ x < b := by
    have c := List.mem_range'_1.mp (perm.mem_iff.mp hx)
    omega
  have digits : Nat.digits b (m*(m+1))=ds := by
    rw [← num]
    exact Nat.digits_ofDigits b (by omega) ds (fun x hx => (range x hx).2)
      (fun hu => Nat.ne_of_gt (range _ (List.getLast_mem hu)).1)
  have perm' : (Nat.digits b (m*(m+1))).Perm (List.range' 1 (b-2)) := by
    rw [digits]; exact perm
  have len := perm'.length_eq
  rw [List.length_range',show b-2=h+h by omega] at len
  have cap := (Nat.digits_length_le_iff (by omega : 1<b) _).mp len.le
  rw [pow_add] at cap
  have small : m < b^h := by
    by_contra! hh
    exact cap.not_ge (Nat.mul_le_mul hh (by omega))
  have bb : b % (b-1)=1 := by
    conv => lhs; lhs; rw [show b=1+(b-1)*1 by omega]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have d := Nat.modEq_digits_sum (b-1) b bb (m*(m+1))
  rw [perm'.sum_eq] at d
  refine ⟨m,small,Nat.modEq_zero_iff_dvd.mp (d.trans (sum_rule b h bh)),?_⟩
  change ((List.range' 1 (b-2)).diff (Nat.digits b (m*(m+1)))).length ≤ 1
  rw [← Multiset.coe_card, ← Multiset.coe_sub,
    Multiset.coe_eq_coe.mpr perm', tsub_self, Multiset.card_zero]
  decide

theorem exact_split :
    OMA.R_oeis_a382055_R1_H3_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun all => ?_,fun ⟨one,many⟩ => main one many⟩
  constructor
  · intro r _
    dsimp only
    intro pp
    obtain ⟨m,small,div,gap⟩ := extract all r
    have cop : Nat.Coprime m (m+1) := Nat.coprime_self_add_right.mpr (by simp)
    rcases (cop.isPrimePow_dvd_mul pp).mp div with h | h
    · obtain ⟨k,eq⟩ := h
      refine ⟨k,0,by decide,Nat.zero_le _,?_⟩
      rw [Nat.sub_zero,← eq]
      exact ⟨small,gap⟩
    · obtain ⟨k,eq⟩ := h
      refine ⟨k,1,le_rfl,by rw [← eq]; omega,?_⟩
      rw [← eq, Nat.add_sub_cancel]
      exact ⟨small,gap⟩
  · intro r _ b _
    obtain ⟨m,small,div,gap⟩ := extract all r
    have u := Nat.mod_modEq m (b-1)
    have d := Nat.modEq_zero_iff_dvd.mp
      ((u.mul (u.add_right 1)).trans (Nat.modEq_zero_iff_dvd.mpr div))
    refine ⟨m%(b-1),m/(b-1),Nat.mod_lt _ (by unfold b; omega),d,?_⟩
    change let t := m%(b-1)+(b-1)*(m/(b-1)); t < b^(4*r+4) ∧
      ((List.range' 1 (b-2)).diff (Nat.digits b (t*(t+1)))).length ≤ 1
    rw [Nat.mod_add_div]
    exact ⟨small,gap⟩

end OMA.R_oeis_a382055_R1_H3_R1_H2_R1
