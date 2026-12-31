import OMAReductions.R_oeis_a318239_R1_H1_R1
import Mathlib

namespace A318239Record

open OMA.S_oeis_a318239

private theorem zmod_power {p a e : ℕ} :
    (a : ZMod p)^e = 1 ↔ a^e % p = 1 % p := by
  simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (a^e) 1 p

private def primitiveCheck (p a : ℕ) : Bool :=
  decide (a^(p-1)%p = 1%p) &&
    (Nat.primeFactorsList (p-1)).all fun q => decide (a^((p-1)/q)%p ≠ 1%p)

private theorem primitive_check_iff {p a : ℕ} (hp : p.Prime) :
    primitiveCheck p a = true ↔ IsPrimitiveRoot (a : ZMod p) (p-1) := by
  have hn : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  simp only [primitiveCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, hf⟩
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_of_pow_and_pow_div_prime hn (zmod_power.mpr h)
    intro q hq hqd he
    exact hf q ((Nat.mem_primeFactorsList (Nat.ne_of_gt hn)).mpr ⟨hq,hqd⟩) (zmod_power.mp he)
  · intro hr
    refine ⟨zmod_power.mp hr.pow_eq_one, ?_⟩
    intro q hq h
    obtain ⟨hpq, hdiv⟩ := (Nat.mem_primeFactorsList (Nat.ne_of_gt hn)).mp hq
    have hl : 0 < (p-1)/q := Nat.div_pos (Nat.le_of_dvd hn hdiv) hpq.pos
    have hu : (p-1)/q < p-1 := Nat.div_lt_self hn hpq.one_lt
    exact ((IsPrimitiveRoot.iff hn).mp hr).2 _ hl hu (zmod_power.mpr h)

private def leastCheck (a p : ℕ) : Bool :=
  decide (p.Prime ∧ 0 < a) && (primitiveCheck p a &&
    (List.range a).all fun j => (j == 0) || !(primitiveCheck p j))

private theorem least_check_iff {a p : ℕ} : leastCheck a p = true ↔ IsLeastPrimitiveRoot a p := by
  simp only [leastCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    IsLeastPrimitiveRoot]
  constructor
  · rintro ⟨⟨hp, ha⟩, hprim, hmin⟩
    refine ⟨hp, ha, (primitive_check_iff hp).mp hprim, ?_⟩
    intro j hj hj' hprim'
    have he := hmin j hj'
    simp [(primitive_check_iff hp).mpr hprim', Nat.ne_of_gt hj] at he
  · rintro ⟨hp, ha, hprim, hmin⟩
    refine ⟨⟨hp, ha⟩, (primitive_check_iff hp).mpr hprim, ?_⟩
    intro j hj
    by_cases hz : j = 0
    · simp [hz]
    · have hnot : primitiveCheck p j ≠ true :=
        fun he => hmin j (Nat.pos_of_ne_zero hz) hj ((primitive_check_iff hp).mp he)
      simp [hz, Bool.eq_false_iff.mpr hnot]

private def checksBefore (b : ℕ) : Bool :=
  (List.range (min 64 (643-64*b))).all fun i => !(leastCheck 11 (64*b+i))

set_option maxRecDepth 2500 in
private theorem earlier_certificate (b : ℕ) (hb : b < 11) : checksBefore b = true := by
  interval_cases b <;> decide +kernel

private theorem not_earlier {q : ℕ} (hq : q < 643) : ¬ IsLeastPrimitiveRoot 11 q := by
  intro h
  let b : Fin 11 := ⟨q/64, by omega⟩
  have hm : q%64 < min 64 (643 - 64*b.val) := by
    dsimp [b]
    omega
  have he := List.all_eq_true.mp (earlier_certificate b.val b.isLt) (q%64) (List.mem_range.mpr hm)
  change (!(leastCheck 11 (64*(q/64)+(q%64)))) = true at he
  have hdiv : 64*(q/64)+(q%64)=q := by omega
  simp [hdiv, least_check_iff.mpr h] at he

private theorem primitive_of_power {p a e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (h : IsPrimitiveRoot ((a^e : ℕ) : ZMod p) (p-1)) :
    IsPrimitiveRoot (a : ZMod p) (p-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [Nat.cast_pow] at h
  have ha : (a : ZMod p) ≠ 0 := by
    intro hz
    have hpow := h.pow_eq_one
    rw [hz, zero_pow he, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] at hpow
    exact zero_ne_one hpow
  have h₁ : orderOf (a : ZMod p) ∣ p-1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ha)
  have h₂ : p-1 ∣ orderOf (a : ZMod p) := by
    rw [h.eq_orderOf]
    exact orderOf_pow_dvd e
  exact IsPrimitiveRoot.iff_orderOf.mpr (Nat.dvd_antisymm h₁ h₂)

private theorem not_least_power {p a e : ℕ} (ha : 0 < a) (hlt : a < a^e) (he : e ≠ 0) :
    ¬ IsLeastPrimitiveRoot (a^e) p := by
  intro h
  exact h.2.2.2 a ha hlt (primitive_of_power h.1 he h.2.2.1)

private theorem first_11 : IsLeastPrimitiveRoot 11 643 := least_check_iff.mp (by decide +kernel)

private theorem smaller {j : ℕ} (hj : j < 11) (h : ∃ q, IsLeastPrimitiveRoot j q) :
    ∃ q < 643, IsLeastPrimitiveRoot j q := by
  interval_cases j
  · obtain ⟨q, hq⟩ := h
    exact (Nat.lt_irrefl 0 hq.2.1).elim
  · exact ⟨2, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨3, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨7, by decide, least_check_iff.mp (by decide +kernel)⟩
  · obtain ⟨q, hq⟩ := h
    exact (not_least_power (a := 2) (e := 2) (by decide) (by decide) (by decide) hq).elim
  · exact ⟨23, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨41, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨71, by decide, least_check_iff.mp (by decide +kernel)⟩
  · obtain ⟨q, hq⟩ := h
    exact (not_least_power (a := 2) (e := 3) (by decide) (by decide) (by decide) hq).elim
  · obtain ⟨q, hq⟩ := h
    exact (not_least_power (a := 3) (e := 2) (by decide) (by decide) (by decide) hq).elim
  · exact ⟨313, by decide, least_check_iff.mp (by decide +kernel)⟩

end A318239Record

theorem OMA.solution : OMA.R_oeis_a318239_R1_H1_R1.H1 := by
  refine ⟨by decide, 643, A318239Record.first_11, ?_, ?_⟩
  · exact fun _ hq => A318239Record.not_earlier hq
  · exact fun _ hj => A318239Record.smaller hj
