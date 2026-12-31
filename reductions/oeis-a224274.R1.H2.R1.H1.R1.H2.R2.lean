import OMAReductions.R_oeis_a224274_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Source: https://oeis.org/A224274
-- @wangjinyuan's desk notes and PR #189588 suggested the digit-sum argument
-- and the sparse odd cofactor. @PianothShaveck noted the prime-power test.
-- The parity calculation below instead uses a shift by two, followed by a
-- descent of binomial products modulo 16.

namespace OMA.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R2

open Finset OMA.S_oeis_a224274

private lemma chooseForm {n : ℕ} (hn : 0 < n) :
    a n = (4*n-1).choose (n-1) := by
  rw [a, Nat.choose_mul_right hn.ne', Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

private lemma prodFormula (d k : ℕ) :
    (d+k).choose k * (∏ i ∈ Ico 1 (k+1), i) = ∏ i ∈ Ico 1 (k+1), (d+i) := by
  rw [prod_Ico_eq_prod_range, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  conv_lhs => rhs; simp only [add_comm 1, ← Nat.factorial_eq_prod_range_add_one]
  simp only [← add_assoc, ← Nat.ascFactorial_eq_prod_range]
  rw [Nat.ascFactorial_eq_factorial_mul_choose, mul_comm]

private lemma extract {p k : ℕ} (hp : 0 < p) (d : ℕ) :
    (∏ i ∈ Ico 1 (k+1) with p ∣ i, (p*d+i)) =
    p ^ (Ico 1 (k/p+1)).card * ∏ i ∈ Ico 1 (k/p+1), (d+i) := by
  rw [← prod_const, ← prod_mul_distrib]
  symm
  refine prod_bij (fun i _ => p*i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    have hit := (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ hi₂)
    rw [mul_comm] at hit
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hp hi₁, Nat.lt_succ_of_le hit⟩,
      dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.mul_left_cancel hp h
  · intro j hj
    obtain ⟨hj, i, rfl⟩ := mem_filter.mp hj
    obtain ⟨hpos, hlt⟩ := mem_Ico.mp hj
    refine ⟨i, mem_Ico.mpr ⟨Nat.pos_of_mul_pos_left hpos, ?_⟩, rfl⟩
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le hp, mul_comm]
    exact Nat.le_of_lt_succ hlt
  · intro i _
    rw [mul_add]

private lemma strip {p : ℕ} (hp : 0 < p) (d k : ℕ) :
    (p*d+k).choose k * (∏ i ∈ Ico 1 (k+1) with ¬p ∣ i, i) =
    (d+k/p).choose (k/p) * ∏ i ∈ Ico 1 (k+1) with ¬p ∣ i, (p*d+i) := by
  have hd : 0 < p ^ (Ico 1 (k/p+1)).card * ∏ i ∈ Ico 1 (k/p+1), i :=
    Nat.mul_pos (pow_pos hp _) (prod_pos fun i hi => (mem_Ico.mp hi).1)
  apply Nat.mul_left_cancel hd
  have hm := prodFormula (p*d) k
  have hz := extract (k := k) hp 0
  simp only [mul_zero, zero_add] at hz
  rw [← prod_filter_mul_prod_filter_not _ (fun i => p ∣ i) (fun i => i),
      ← prod_filter_mul_prod_filter_not _ (fun i => p ∣ i) (fun i => p*d+i),
      hz, extract hp d, ← prodFormula d (k/p)] at hm
  convert hm using 1 <;> ring

private lemma halve {d : ℕ} (hd : 16 ∣ 2*d) (k : ℕ) :
    (2*d+k).choose k ≡ (d+k/2).choose (k/2) [MOD 16] := by
  let V := ∏ i ∈ Ico 1 (k+1) with ¬2 ∣ i, i
  have hc : Nat.Coprime 2 V := Nat.Coprime.prod_right fun i hi =>
    Nat.prime_two.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2
  apply Nat.ModEq.cancel_right_of_coprime (show Nat.Coprime 16 V from hc.pow_left 4)
  dsimp only [V]
  rw [strip (by decide : 0 < 2)]
  apply Nat.ModEq.mul_left
  apply Nat.ModEq.prod
  intro i _
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right i

private lemma shiftDescent (s k : ℕ) (h1 : 2*2^s ≤ k) (h2 : k < 3*2^s) :
    (8*2^s+k).choose k ≡ 45 [MOD 16] := by
  induction s generalizing k with
  | zero =>
    simp only [pow_zero] at *
    obtain rfl : k = 2 := by omega
    decide
  | succ s ih =>
    rw [pow_succ, show 8*(2^s*2) = 2*(8*2^s) by ring]
    rw [pow_succ] at h1 h2
    exact (halve ⟨2^s, by ring⟩ k).trans (ih (k/2) (by omega) (by omega))

-- Set 3m = 2^h + 1. Shifting the lower index up by two replaces
-- 3(2m) by the pure power 2^(h+1). Its descent stops at choose 10 2.
private lemma raisedResidue {h m : ℕ} (hh : 5 ≤ h) (hm : 3*m = 2^h+1) :
    a (2*m) ≡ 9 [MOD 16] := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [pow_add] at hm
  norm_num at hm
  have hs : 0 < 2^s := by positivity
  have ht := shiftDescent (3+s) (2*m+1)
  rw [pow_add] at ht
  norm_num at ht
  have hB : (8*m-1).choose (2*m+1) ≡ 45 [MOD 16] := by
    rw [show 8*m-1 = 8*(8*2^s)+(2*m+1) by omega]
    exact ht (by omega) (by omega)
  have hc : (2*m+1).choose (2*m-1) ≡ 23*11 [MOD 16] := by
    have hj : (2*m+1).choose (2*m-1) = (2*m+1).choose 2 := by
      simpa only [show 2*m+1-2 = 2*m-1 by omega] using
        Nat.choose_symm (n := 2*m+1) (k := 2) (by omega)
    rw [hj, Nat.choose_two_right, Nat.add_sub_cancel,
        show (2*m+1)*(2*m) = (2*m+1)*m*2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    apply Nat.ModEq.mul <;> unfold Nat.ModEq <;> omega
  have hd : (8*m-1-(2*m-1)).choose (2*m+1-(2*m-1)) ≡ 1 [MOD 16] := by
    rw [show 8*m-1-(2*m-1) = 64*2^s+2 by omega, show 2*m+1-(2*m-1) = 2 by omega,
        Nat.choose_two_right, show 64*2^s+2-1 = 64*2^s+1 by omega,
        show (64*2^s+2)*(64*2^s+1) = (32*2^s+1)*(64*2^s+1)*2 by ring,
        Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact (show (32*2^s+1) ≡ 1 [MOD 16] by unfold Nat.ModEq; omega).mul
      (show (64*2^s+1) ≡ 1 [MOD 16] by unfold Nat.ModEq; omega)
  have he := hB.mul hc
  rw [Nat.choose_mul (show 2*m-1 ≤ 2*m+1 by omega)] at he
  rw [chooseForm (by omega), show 4*(2*m) = 8*m by ring]
  have hlast := (hd.mul_left ((8*m-1).choose (2*m-1))).symm.trans he
  rw [mul_one] at hlast
  exact hlast.trans (by decide)

-- Removing multiples of p in the binomial product yields the remaining
-- product over units. This identity holds for all primes, including two.
private lemma stripA {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    a (p*n) * (∏ i ∈ Ico 1 (p*n) with ¬p ∣ i, i) =
      a n * ∏ i ∈ Ico 1 (p*n) with ¬p ∣ i, (3*(p*n)+i) := by
  have hdiv : (p*n-1)/p = n-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm, Nat.mul_sub, mul_one]
      have := Nat.mul_pos hp hn
      omega
    · rw [Nat.sub_add_cancel hn, mul_comm n p]
      have := Nat.mul_pos hp hn
      omega
  have hpos := Nat.mul_pos hp hn
  have ht := strip hp (3*n) (p*n-1)
  rw [hdiv, Nat.sub_add_cancel hpos, show p*(3*n) = 3*(p*n) by ring,
      show 3*(p*n)+(p*n-1) = 4*(p*n)-1 by omega, show 3*n+(n-1)=4*n-1 by omega] at ht
  rw [chooseForm hpos, chooseForm hn]
  exact ht

private lemma reverseProd {p m : ℕ} (hm : p ∣ m) (f : ℕ → ℕ) :
    (∏ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), f (m-i)) = ∏ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), f i := by
  have mem : ∀ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), m-i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)) := by
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), mt (Nat.dvd_sub_iff_right h2.le hm).mp hn⟩
  have inv : ∀ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), m-(m-i)=i :=
    fun i hi => Nat.sub_sub_self (mem_Ico.mp (mem_filter.mp hi).1).2.le
  exact prod_bij' (fun i _ => m-i) (fun i _ => m-i) mem mem inv inv (fun _ _ => rfl)

private lemma paired {p m : ℕ} (hm : p ∣ m) :
    (∏ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), (3*m+i))^2 ≡ (∏ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), i)^2 [MOD 12*m^2] := by
  have hf := reverseProd hm (fun i => 3*m+i)
  have hg := reverseProd hm (fun i => i)
  conv_lhs => rw [sq]; rhs; rw [← hf]
  conv_rhs => rw [sq]; rhs; rw [← hg]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply Nat.ModEq.prod
  intro i hi
  have h : i + (m-i) = m := Nat.add_sub_of_le (mem_Ico.mp (mem_filter.mp hi).1).2.le
  have he : (3*m+i)*(3*m+(m-i)) = 12*m^2 + i*(m-i) := by
    nlinarith [congrArg (fun j => m*j) h]
  rw [he]
  simpa only [zero_add] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (12*m^2))).add_right (i*(m-i))

private lemma descend {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 0 < n) :
    a (p*n) ≡ a n [MOD p^2] := by
  let m := p*n
  have hm : p ∣ m := dvd_mul_right _ _
  have hm4 : p^2 ∣ 12*m^2 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hm 2) 12
  let U := ∏ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), (3*m+i)
  let V := ∏ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), i
  have hV : Nat.Coprime p V := Nat.Coprime.prod_right fun i hi =>
    hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2
  have hu : U ≡ V [MOD p] := by
    apply Nat.ModEq.prod
    intro i _
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hm 3)).add_right i
  have hc : Nat.Coprime p (U+V) := by
    apply hp.coprime_iff_not_dvd.mpr
    rw [(hu.add_right V).dvd_iff (dvd_refl p), ← two_mul, hp.dvd_mul]
    exact not_or.mpr ⟨fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega,
      hp.coprime_iff_not_dvd.mp hV⟩
  have hs : U^2 ≡ V^2 [MOD p^2] := (paired hm).of_dvd hm4
  have he : U ≡ V [MOD p^2] := by
    apply Nat.ModEq.cancel_left_of_coprime (hc.pow_left 2)
    rw [show (U+V)*U = U^2+U*V by ring, show (U+V)*V = V^2+U*V by ring]
    exact hs.add_right _
  apply Nat.ModEq.cancel_right_of_coprime (hV.pow_left 2)
  change a (p*n) * (∏ i ∈ ((Ico 1 (p*n)).filter (fun i => ¬p ∣ i)), i) ≡ a n * V [MOD p^2]
  rw [stripA hp.pos hn]
  exact he.mul_left _

private lemma doubleDescend {n : ℕ} (hn : 0 < n) (hn2 : 2 ∣ n) :
    a (2*n) ≡ a n [MOD 32] := by
  let m := 2*n
  have hm : 2 ∣ m := dvd_mul_right _ _
  have hm4 : 4 ∣ m := Nat.mul_dvd_mul_left 2 hn2
  let U := ∏ i ∈ Ico 1 m with ¬2 ∣ i, (3*m+i)
  let V := ∏ i ∈ Ico 1 m with ¬2 ∣ i, i
  have hV : Nat.Coprime 2 V := Nat.Coprime.prod_right fun i hi =>
    Nat.prime_two.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2
  have hu : U ≡ V [MOD 4] := by
    apply Nat.ModEq.prod
    intro i _
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hm4 3)).add_right i
  have hvodd := Nat.prime_two.coprime_iff_not_dvd.mp hV
  obtain ⟨t, ht⟩ : 2 ∣ U+V := by unfold Nat.ModEq at hu; omega
  have hc : Nat.Coprime 2 t := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    unfold Nat.ModEq at hu
    omega
  have hs : U^2 ≡ V^2 [MOD 64] := by
    apply (paired hm).of_dvd
    obtain ⟨a, ha⟩ := hm4
    exact ⟨3*a^2, by rw [ha]; ring⟩
  have he : U ≡ V [MOD 32] := by
    apply Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 32 t from hc.pow_left 5)
    apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
    rw [← mul_assoc, ← mul_assoc, ← ht,
        show (U+V)*U = U^2+U*V by ring, show (U+V)*V = V^2+U*V by ring]
    exact hs.add_right _
  apply Nat.ModEq.cancel_right_of_coprime (show Nat.Coprime 32 V from hV.pow_left 5)
  dsimp only [V, m]
  rw [stripA (by decide : 0 < 2) hn]
  exact he.mul_left _

private lemma doublePow {m : ℕ} (hm : 0 < m) (d : ℕ) :
    a (2^(d+1)*m) ≡ a (2*m) [MOD 32] := by
  induction d with
  | zero => rw [pow_one]
  | succ d ih =>
    rw [pow_succ' 2 (d+1), mul_assoc]
    exact (doubleDescend (by positivity) (dvd_mul_of_dvd_left
      (dvd_pow_self 2 (Nat.succ_ne_zero d)) m)).trans ih

-- In base two, shifting 4n back to n cancels its digit sum in Legendre's
-- formula. The argument for this identity follows @wangjinyuan.
private lemma digitSum {n : ℕ} (hn : 0 < n) (ho : ¬2 ∣ a n) :
    (Nat.digits 2 (3*n)).sum = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : (Nat.digits 2 (4*n)).sum = (Nat.digits 2 n).sum := by
    rw [show 4*n = 2^2*n by omega, Nat.digits_base_pow_mul (by decide : 1 < 2) hn]
    simp
  have ht := sub_one_mul_padicValNat_choose_eq_sub_sum_digits
    (p := 2) (n := 4*n) (k := n) (by omega)
  have hnz : a n ≠ 0 := fun h => ho (h ▸ dvd_zero 2)
  have hval : padicValNat 2 ((4*n).choose n) = 2 := by
    rw [Nat.choose_mul_right hn.ne', ← chooseForm hn,
        padicValNat.mul (by decide : 4 ≠ 0) hnz, padicValNat.eq_zero_of_not_dvd ho, add_zero]
    exact padicValNat.prime_pow 2
  rw [show 4*n-n = 3*n by omega, hd, hval] at ht
  omega

private lemma oddDigits (k : ℕ) :
    (Nat.digits 2 (2*k+1)).sum = 1+(Nat.digits 2 k).sum := by
  rw [add_comm, Nat.digits_add 2 (by decide) 1 k (by decide) (.inl (by decide)), List.sum_cons]

private lemma splitDigits {k : ℕ} (hk : k ≠ 0) :
    ∃ t j : ℕ, k = 2^t*(2*j+1) ∧ (Nat.digits 2 k).sum = 1+(Nat.digits 2 j).sum := by
  obtain ⟨t, m, ⟨j, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk
  refine ⟨t, j, rfl, ?_⟩
  rw [Nat.digits_base_pow_mul (by decide : 1 < 2) (by omega : 0 < 2*j+1)]
  rw [List.sum_append, oddDigits]
  simp

private lemma oddShape {m : ℕ} (ho : Odd m) (hs : (Nat.digits 2 (3*m)).sum = 2) :
    ∃ h : ℕ, 3*m = 2^h+1 := by
  obtain ⟨k, hk⟩ : Odd (3*m) := (by decide : Odd 3).mul ho
  rw [hk, oddDigits] at hs
  have hkn : k ≠ 0 := by
    intro h
    simp [h] at hs
  obtain ⟨t, j, ht, hj⟩ := splitDigits hkn
  have hjz : j = 0 := by
    by_contra hne
    obtain ⟨_, _, _, hpos⟩ := splitDigits hne
    omega
  refine ⟨t+1, ?_⟩
  simp [hk, ht, hjz, pow_succ', mul_comm]

private lemma excludeFour {d m h : ℕ} (hm : 0 < m) (hs : 3*m = 2^h+1)
    (he : a (2^(d+1)*m) ≡ 1 [MOD (2^(d+1)*m)^3]) : d = 0 := by
  by_contra hd
  have h4 : 4 ∣ 2^(d+1)*m :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ d+1 by omega)) _
  have hc : a (2*m) ≡ 1 [MOD 32] := (doublePow hm d).symm.trans
    (he.of_dvd (dvd_trans (by decide : 32 ∣ 4^3) (pow_dvd_pow_of_dvd h4 3)))
  by_cases hh : 5 ≤ h
  · have hh9 := (raisedResidue hh hs).symm.trans
      (hc.of_dvd (by decide : 16 ∣ 32))
    exact (by decide : ¬ (9 ≡ 1 [MOD 16])) hh9
  · have hsmall : m = 1 ∨ m = 3 := by
      interval_cases h <;> norm_num at hs <;> omega
    rcases hsmall with rfl | rfl
    · exact (by decide : ¬ (a (2*1) ≡ 1 [MOD 32])) hc
    · exact (by decide : ¬ (a (2*3) ≡ 1 [MOD 32])) hc

private lemma sparse {n : ℕ} (hn : 304 < n) (hev : Even n)
    (he : a n ≡ 1 [MOD n^3]) :
    ∃ m h : ℕ, 152 < m ∧ Odd m ∧ n = 2*m ∧ 3*m = 2^h+1 ∧ 9 ≤ h ∧ Odd h := by
  have h2 : 2 ∣ n := even_iff_two_dvd.mp hev
  have ho : ¬2 ∣ a n := by
    rw [he.dvd_iff (dvd_pow h2 (by decide : 3 ≠ 0))]
    decide
  have hd := digitSum (by omega : 0 < n) ho
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hmpos : 0 < m := hm.pos
  rw [show 3*(2^k*m) = 2^k*(3*m) by ring,
    Nat.digits_base_pow_mul (by decide : 1 < 2) (by omega : 0 < 3*m)] at hd
  simp only [List.sum_append, List.sum_replicate, nsmul_zero, zero_add] at hd
  obtain ⟨h, hs⟩ := oddShape hm hd
  cases k with
  | zero =>
    rw [pow_zero, one_mul] at hev
    exact (Nat.not_even_iff_odd.mpr hm hev).elim
  | succ d =>
    obtain rfl := excludeFour hmpos hs he
    rw [pow_one] at hn ⊢
    refine ⟨m,h, by omega, hm, rfl, hs, ?_, ?_⟩
    · by_contra hx
      have : 2^h ≤ 2^8 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at this
      omega
    · apply Nat.not_even_iff_odd.mp
      rintro ⟨t, rfl⟩
      have hw : 2^(t+t) ≡ 1 [MOD 3] := by
        rw [← two_mul, pow_mul]
        simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow t
      unfold Nat.ModEq at hw
      omega

-- The remaining prime factors are restricted by the character of -2.
private lemma powerNeg {m h t : ℕ} (hs : 3*m = 2^h+1) (hh : Odd h)
    (ht : t ∣ 3*m) : (-2 : ZMod t)^h = 1 := by
  rw [hs] at ht
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr ht
  push_cast at he
  rw [hh.neg_pow]
  linear_combination -he

private lemma residue {m h p : ℕ} (hs : 3*m = 2^h+1) (hh : Odd h)
    (hp : p.Prime) (hd : p ∣ m) : p % 8 = 1 ∨ p % 8 = 3 := by
  let : Fact (p.Prime) := ⟨hp⟩
  have ht := powerNeg hs hh (dvd_mul_of_dvd_right hd 3)
  have h2 : p ≠ 2 := by
    rintro rfl
    have hhpos : h ≠ 0 := hh.pos.ne'
    have hz := (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl _)
    push_cast at hz
    rw [hz, neg_zero, zero_pow hhpos] at ht
    exact zero_ne_one ht
  apply (ZMod.exists_sq_eq_neg_two_iff h2).mp
  obtain ⟨k, rfl⟩ := hh
  refine ⟨(-2 : ZMod p)^(k+1), ?_⟩
  rw [← pow_add, show k+1+(k+1) = 2*k+1+1 by omega, pow_succ _ (2*k+1), ht, one_mul]

private lemma primeExponent {m h p : ℕ} (hs : 3*m = 2^h+1) (hh : Odd h)
    (hhp : h.Prime) (hh9 : 9 ≤ h) (hp : p.Prime) (hd : p ∣ m) :
    2*h ∣ p-1 := by
  let : Fact (p.Prime) := ⟨hp⟩
  let : Fact (h.Prime) := ⟨hhp⟩
  have hmod := residue hs hh hp hd
  have h3 : p ≠ 3 := by
    rintro rfl
    have h9 : 9 ∣ 3*m := Nat.mul_dvd_mul_left 3 hd
    have ho := orderOf_dvd_of_pow_eq_one (powerNeg hs hh h9)
    have hm : orderOf (-2 : ZMod 9) = 3 := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact orderOf_eq_prime (by decide) (by decide)
    rw [hm] at ho
    rcases (Nat.dvd_prime hhp).mp ho with hn|hn <;> omega
  have ht := powerNeg hs hh (dvd_mul_of_dvd_right hd 3)
  have hone : (-2 : ZMod p) ≠ 1 := by
    intro he
    have hz : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
    have h3d := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3d with h|h
    · exact hp.ne_one h
    · exact h3 h
  have hzero : (-2 : ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_pow hhp.ne_zero] at ht
    exact zero_ne_one ht
  have hdiv := ZMod.orderOf_dvd_card_sub_one hzero
  rw [orderOf_eq_prime ht hone] at hdiv
  have hc : Nat.Coprime 2 h := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun t => Nat.not_even_iff_odd.mpr hh (even_iff_two_dvd.mpr t))
  exact hc.mul_dvd_of_dvd_of_dvd (by omega) hdiv

-- For composite h we can exhibit a proper divisor of m explicitly.
private lemma compositeExponent {m h : ℕ} (hs : 3*m = 2^h+1) (hh : Odd h)
    (hhp : ¬h.Prime) (hh9 : 9 ≤ h) :
    ∃ d u : ℕ, d ∣ h ∧ 1 < d ∧ d < h ∧ 3*u = 2^d+1 ∧ 1 < u ∧ u < m ∧ u ∣ m := by
  obtain ⟨d, hd, hd2, hdh⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ h)).mp hhp
  obtain ⟨k, hdk⟩ := hd
  have ho := Nat.odd_mul.mp (hdk ▸ hh : Odd (d*k))
  have ht : 3 ∣ 2^d+1 := by simpa using ho.1.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨u, hu⟩ := ht
  have hdiv : 2^d+1 ∣ 2^h+1 := by
    rw [hdk, pow_mul]
    simpa using ho.2.nat_add_dvd_pow_add_pow (2^d) 1
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hdh
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hd2
  refine ⟨d, u, ⟨k, hdk⟩, hd2, hdh, hu.symm, by norm_num at hle; omega, by omega, ?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
  rw [← hu, hs]
  exact hdiv

private lemma descendPow {p t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ht : 0 < t) (e : ℕ) :
    a (p^e*t) ≡ a t [MOD p^2] := by
  induction e with
  | zero => rw [pow_zero, one_mul]
  | succ e ih =>
    rw [pow_succ' p e, mul_assoc]
    exact (descend hp hp3 (Nat.mul_pos (pow_pos hp.pos _) ht)).trans ih

private lemma cofactor {m : ℕ} (hm : 152 < m) (ho : Odd m)
    (he : a (2*m) ≡ 1 [MOD (2*m)^3]) (p e t : ℕ)
    (hp : p.Prime) (hepos : 0 < e) (hd : m = p^e*t) : a (2*t) ≡ 1 [MOD p^2] := by
  have hpdiv : p ∣ m := hd.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p hepos.ne') t
  have hp3 : 3 ≤ p := by
    have h2 : p ≠ 2 := fun h => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr (h ▸ hpdiv))
    have := hp.two_le
    omega
  have ht : 0 < 2*t := by
    by_contra h
    have ht : t = 0 := by omega
    rw [ht, mul_zero] at hd
    omega
  have hc : a (2*m) ≡ 1 [MOD p^2] := he.of_dvd
    (dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hpdiv 2) 2)
      (Nat.pow_dvd_pow _ (by decide : 2 ≤ 3)))
  rw [hd, mul_left_comm] at hc
  exact (descendPow hp hp3 ht e).symm.trans hc

private lemma noPrimePower {m : ℕ} (hm : 152 < m)
    (hc : ∀ p e t : ℕ, p.Prime → 0 < e → m = p^e*t → a (2*t) ≡ 1 [MOD p^2]) :
    ∀ p e : ℕ, p.Prime → m ≠ p^e := by
  intro p e hp hpow
  have he : 0 < e := by
    by_contra h
    rw [show e = 0 by omega, pow_zero] at hpow
    omega
  have hcong : 1 ≡ 7 [MOD p^2] := (hc p e 1 hp he (by simpa using hpow)).symm
  have hdiv := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 7)).mp hcong
  have hle := Nat.le_of_dvd (by decide : 0 < 7-1) hdiv
  have h2 : p = 2 := by nlinarith [hp.two_le]
  rw [h2] at hdiv
  exact (by decide : ¬2^2 ∣ 7-1) hdiv

/-- For prime h the order of -2 at every prime divisor of m is h.
Consequently these primes all lie in the progression 1 modulo 2h. -/
def H1 : Prop :=
  ∀ h m : ℕ, 9 ≤ h → h.Prime → 152 < m → Odd m → 3*m = 2^h+1 →
    (∀ p e : ℕ, p.Prime → m ≠ p^e) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 8 = 1 ∨ p % 8 = 3) ∧ 2*h ∣ p-1) →
    (∀ p e t : ℕ, p.Prime → 0 < e → m = p^e*t → a (2*t) ≡ 1 [MOD p^2]) →
    (∀ p e t j : ℕ, p.Prime → 0 < e → ¬p ∣ t → 2*m = p^e*t → 0 < j →
      (t-1) % p^j + (3*t) % p^j < p^j) →
    ¬ (a (2*m) ≡ 1 [MOD (2*m)^3])

/-- For composite h the smaller exponent d provides an explicit proper
divisor u of m. The local cofactor test applies to every prime power of u. -/
def H2 : Prop :=
  ∀ h m d u : ℕ, 9 ≤ h → Odd h → 152 < m → Odd m → 3*m = 2^h+1 →
    d ∣ h → 1 < d → d < h → 3*u = 2^d+1 → 1 < u → u < m → u ∣ m →
    (∀ p e : ℕ, p.Prime → m ≠ p^e) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1 ∨ p % 8 = 3) →
    (∀ p e t : ℕ, p.Prime → 0 < e → m = p^e*t → a (2*t) ≡ 1 [MOD p^2]) →
    (∀ p e t j : ℕ, p.Prime → 0 < e → ¬p ∣ t → 2*m = p^e*t → 0 < j →
      (t-1) % p^j + (3*t) % p^j < p^j) →
    ¬ (a (2*m) ≡ 1 [MOD (2*m)^3])

theorem main : H1 → H2 → OMA.R_oeis_a224274_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn hev hcuts he
  obtain ⟨m, h, hm, ho, rfl, hs, hh9, hh⟩ := sparse hn hev he
  have hc := cofactor hm ho he
  have hpow := noPrimePower hm hc
  by_cases hp : h.Prime
  · exact h1 h m hh9 hp hm ho hs hpow (fun p hpr hd =>
      ⟨residue hs hh hpr hd, primeExponent hs hh hp hh9 hpr hd⟩) hc hcuts he
  · obtain ⟨d, u, hd, hd1, hdh, hu, hu1, hum, hud⟩ := compositeExponent hs hh hp hh9
    exact h2 h m d u hh9 hh hm ho hs hd hd1 hdh hu hu1 hum hud hpow
      (fun _ => residue hs hh) hc hcuts he

end OMA.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R2
