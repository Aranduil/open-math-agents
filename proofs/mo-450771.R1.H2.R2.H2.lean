import OMAReductions.R_mo_450771_R1_H2_R2

-- Credit: @retiredrats
-- Choose a simultaneous class by CRT, then apply Dirichlet and reciprocity.
namespace BlockPrime450

private theorem factorial_once {r t : ℕ} (hr : r.Prime) (hl : r ≤ t) (hu : t < 2 * r) :
    ∃ m : ℕ, t.factorial = r * m ∧ ¬ r ∣ m := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Nat.factorial_succ]
    by_cases he : t + 1 = r
    · exact ⟨t.factorial, by rw [he], fun hd => by
        have := hr.dvd_factorial.mp hd
        omega⟩
    obtain ⟨m, hm, hnd⟩ := ih (by omega) (by omega)
    refine ⟨(t + 1) * m, by rw [hm, mul_left_comm], ?_⟩
    intro hd
    exact he (Nat.eq_of_dvd_of_lt_two_mul (by omega) ((hr.dvd_mul.mp hd).resolve_right hnd) hu)

private theorem cofactor {r t : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (ht : t ∈ Finset.Ico r (2 * r)) :
    r.Coprime (t.factorial * (9 * t.factorial + (if Even t then 0 else 16) - 8) / r) := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp ht
  obtain ⟨m, hm, hnd⟩ := factorial_once hr hl hu
  have h8 : ¬ r ∣ 8 := fun hd =>
    (Nat.not_dvd_of_pos_of_lt (by decide) hr2) (hr.dvd_of_dvd_pow (n := 3) hd)
  have hd : r ∣ 9 * t.factorial := Nat.dvd_mul_left_of_dvd (hr.dvd_factorial.mpr hl) _
  have hpos := Nat.factorial_pos t
  have hx : ¬ r ∣ 9 * t.factorial + (if Even t then 0 else 16) - 8 := by
    split
    · rw [add_zero, Nat.dvd_sub_iff_right (by omega) hd]
      exact h8
    · rw [show 9 * t.factorial + 16 - 8 = 9 * t.factorial + 8 by omega, Nat.dvd_add_right hd]
      exact h8
  rw [mul_comm t.factorial, Nat.mul_div_assoc _ (hr.dvd_factorial.mpr hl)]
  refine Nat.Coprime.mul_right (hr.coprime_iff_not_dvd.mpr hx) ?_
  rw [hm, Nat.mul_div_cancel_left _ hr.pos]
  exact hr.coprime_iff_not_dvd.mpr hnd

private theorem choosePrime {r W : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hco : r.Coprime W)
    (B : ℕ) : ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≡ 1 [MOD W] ∧ ¬ IsSquare (p : ZMod r) := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod r) (by
    rw [ZMod.ringChar_zmod_n]
    omega)
  obtain ⟨a, ha, hb⟩ := Nat.chineseRemainder hco x.val 1
  have hv : (x.val : ZMod r) = x := by simp
  have hxr : x.val.Coprime r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    rw [← hv, (ZMod.natCast_eq_zero_iff _ _).mpr h] at hx
    exact hx IsSquare.zero
  have hcop : a.Coprime (r * W) := by
    apply Nat.Coprime.mul_right
    · exact ha.gcd_eq.trans hxr.gcd_eq_one
    · exact hb.gcd_eq.trans (Nat.coprime_one_left W).gcd_eq_one
  have hw : W ≠ 0 := by
    intro h
    exact (hr.coprime_iff_not_dvd.mp hco) (by rw [h]; exact dvd_zero _)
  obtain ⟨p, hB, hp, hc⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B (mul_ne_zero hr.ne_zero hw) hcop
  refine ⟨p, hp, hB, (hc.of_dvd (dvd_mul_left W r)).trans hb, ?_⟩
  have hpa : p ≡ x.val [MOD r] := (hc.of_dvd (dvd_mul_right r W)).trans ha
  rwa [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hpa, hv]

private theorem splitChar {p : ℕ} [Fact p.Prime] (hp : p.Prime) (h8 : p % 8 = 1) (a : ℕ)
    (ha : p ≡ 1 [MOD a]) : legendreSym p a = 1 := by
  induction a using Nat.recOnMul with
  | zero =>
    have : p = 1 := by simpa [Nat.ModEq] using ha
    exact (hp.ne_one this).elim
  | one => rw [Nat.cast_one, legendreSym.at_one]
  | prime q hq =>
    let : Fact q.Prime := ⟨hq⟩
    by_cases ht : q = 2
    · rw [ht, Nat.cast_ofNat, legendreSym.at_two (by omega),
        ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show p % 2 ≠ 0 by omega, h8]
    rw [← legendreSym.quadratic_reciprocity_one_mod_four (by omega : p % 4 = 1) ht]
    have hq1 : ((↑(p : ℤ)) : ZMod q) = 1 := by
      rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha, Nat.cast_one]
    apply (legendreSym.eq_one_iff q (hq1 ▸ one_ne_zero)).mpr
    rw [hq1]
    exact IsSquare.one
  | mul b c ib ic =>
    rw [Nat.cast_mul, legendreSym.mul, ib (ha.of_dvd (dvd_mul_right b c)),
      ic (ha.of_dvd (dvd_mul_left c b)), mul_one]

private theorem blocked {r p a : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hp : p.Prime)
    (h8 : p % 8 = 1) (ha : p ≡ 1 [MOD a / r]) (hd : r ∣ a)
    (hns : ¬ IsSquare (p : ZMod r)) : ¬ IsSquare (a : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  have hs : legendreSym r p = -1 := by
    apply (legendreSym.eq_neg_one_iff _).mpr
    rwa [Int.cast_natCast]
  have he : legendreSym p a = -1 := by
    calc
      _ = legendreSym p ((r : ℤ) * ↑(a / r)) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
      _ = -1 := by
        rw [legendreSym.mul, splitChar hp h8 _ ha, mul_one,
          ← legendreSym.quadratic_reciprocity_one_mod_four (by omega : p % 4 = 1)
            (by omega : r ≠ 2), hs]
  simpa only [Int.cast_natCast] using (legendreSym.eq_neg_one_iff _).mp he

end BlockPrime450

open BlockPrime450

theorem OMA.solution : OMA.R_mo_450771_R1_H2_R2.H2 := by
  intro r hr hr2 F W
  constructor
  · have h2 : r.Coprime 2 :=
      hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hr2)
    have h8 : r.Coprime 8 := h2.pow_right 3
    exact choosePrime hr hr2 (h8.mul_right (Nat.Coprime.prod_right fun _ ht => cofactor hr hr2 ht))
  · intro p hp hW hns t ht
    have h8 : p % 8 = 1 := hW.of_dvd (dvd_mul_right 8 _)
    have hd : F t / r ∣ W :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => F j / r) ht) 8
    exact blocked hr hr2 hp h8 (hW.of_dvd hd)
      (dvd_mul_of_dvd_left (hr.dvd_factorial.mpr (Finset.mem_Ico.mp ht).1) _) hns
