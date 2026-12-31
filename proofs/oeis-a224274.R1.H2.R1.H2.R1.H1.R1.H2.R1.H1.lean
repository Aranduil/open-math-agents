import OMAReductions.R_oeis_a224274_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Source: https://oeis.org/A224274. Step H1 of the split at 600.
-- The finite certificate adapts @niclorusso's fast binomial computation from
-- proofs/oeis-a224274.R1.H2.R1.H2.R1.H1.R1.H1.lean (the range up to 300).

/-! The descent here takes place in ℕ. Reverse the product over the indices
prime to p and multiply it by its reversal. Pairing i with n-i introduces
the error 12 n². Since the original numerator and denominator agree modulo
p, their sum is a unit modulo p when p is odd. Thus we can pass from the
squared congruence back to the original one. -/

open Finset OMA.S_oeis_a224274

private lemma prodFormula {n : ℕ} (hn : 0 < n) :
    a n * (∏ i ∈ Ico 1 n, i) = ∏ i ∈ Ico 1 n, (3*n+i) := by
  have h := Nat.add_one_mul_choose_eq (4*n-1) (n-1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hn] at h
  have he : (4*n).choose n = (4*n-1).choose (n-1) * 4 := by
    apply Nat.mul_right_cancel hn
    rw [← h]
    ring
  rw [a, he, Nat.mul_div_cancel _ (by decide : 0 < 4),
      prod_Ico_eq_prod_range, prod_Ico_eq_prod_range]
  conv_lhs => rhs; simp only [add_comm 1, ← Nat.factorial_eq_prod_range_add_one]
  simp only [← add_assoc, ← Nat.ascFactorial_eq_prod_range]
  rw [Nat.ascFactorial_eq_factorial_mul_choose, show 3*n+(n-1)=4*n-1 by omega, mul_comm]

private lemma extract {p n : ℕ} (hp : 0 < p) (d : ℕ) :
    (∏ i ∈ Ico 1 (p*n) with p ∣ i, (p*d+i)) =
    p ^ (Ico 1 n).card * ∏ i ∈ Ico 1 n, (d+i) := by
  rw [← prod_const, ← prod_mul_distrib]
  symm
  refine prod_bij (fun i _ => p*i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hp hi₁, (Nat.mul_lt_mul_left hp).mpr hi₂⟩,
      dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.mul_left_cancel hp h
  · intro j hj
    obtain ⟨hj, i, rfl⟩ := mem_filter.mp hj
    obtain ⟨hpos, hlt⟩ := mem_Ico.mp hj
    exact ⟨i, mem_Ico.mpr ⟨Nat.pos_of_mul_pos_left hpos, (Nat.mul_lt_mul_left hp).mp hlt⟩, rfl⟩
  · intro i _
    rw [mul_add]

private def indices (p n : ℕ) := (Ico 1 n).filter (fun i => ¬ p ∣ i)

private lemma strip {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    a (p*n) * (∏ i ∈ indices p (p*n), i) =
    a n * ∏ i ∈ indices p (p*n), (3*(p*n)+i) := by
  have hd : 0 < p ^ (Ico 1 n).card * ∏ i ∈ Ico 1 n, i :=
    Nat.mul_pos (pow_pos hp _) (prod_pos fun i hi => (mem_Ico.mp hi).1)
  apply Nat.mul_left_cancel hd
  have hm := prodFormula (Nat.mul_pos hp hn)
  have hz := extract (n := n) hp 0
  simp only [mul_zero, zero_add] at hz
  have ht := extract (n := n) hp (3*n)
  rw [show p*(3*n)=3*(p*n) by ring] at ht
  rw [← prod_filter_mul_prod_filter_not _ (fun i => p ∣ i) (fun i => i),
      ← prod_filter_mul_prod_filter_not _ (fun i => p ∣ i) (fun i => 3*(p*n)+i),
      hz, ht, ← prodFormula hn] at hm
  unfold indices
  convert hm using 1 <;> ring

private lemma reverseProd {p m : ℕ} (hm : p ∣ m) (f : ℕ → ℕ) :
    (∏ i ∈ indices p m, f (m-i)) = ∏ i ∈ indices p m, f i := by
  have mem : ∀ i ∈ indices p m, m-i ∈ indices p m := by
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), mt (Nat.dvd_sub_iff_right h2.le hm).mp hn⟩
  have inv : ∀ i ∈ indices p m, m-(m-i)=i :=
    fun i hi => Nat.sub_sub_self (mem_Ico.mp (mem_filter.mp hi).1).2.le
  exact prod_bij' (fun i _ => m-i) (fun i _ => m-i) mem mem inv inv (fun _ _ => rfl)

private lemma paired {p m : ℕ} (hm : p ∣ m) :
    (∏ i ∈ indices p m, (3*m+i))^2 ≡ (∏ i ∈ indices p m, i)^2 [MOD m^2] := by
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
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (m^2) 12)).add_right (i*(m-i))

private lemma descend {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hd : p ∣ n) :
    a (p*n) ≡ a n [MOD p^4] := by
  let m := p*n
  have hm : p ∣ m := dvd_mul_right _ _
  have hm4 : p^4 ∣ m^2 := by
    rw [show p^4 = (p*p)^2 by ring]
    exact pow_dvd_pow_of_dvd (Nat.mul_dvd_mul_left p hd) 2
  let U := ∏ i ∈ indices p m, (3*m+i)
  let V := ∏ i ∈ indices p m, i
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
  have hs : U^2 ≡ V^2 [MOD p^4] := (paired hm).of_dvd hm4
  have he : U ≡ V [MOD p^4] := by
    apply Nat.ModEq.cancel_left_of_coprime (hc.pow_left 4)
    rw [show (U+V)*U = U^2+U*V by ring, show (U+V)*V = V^2+U*V by ring]
    exact hs.add_right _
  apply Nat.ModEq.cancel_right_of_coprime (hV.pow_left 4)
  change a (p*n) * (∏ i ∈ indices p (p*n), i) ≡ a n * V [MOD p^4]
  rw [strip hp.pos hn]
  exact he.mul_left _

private lemma descendPow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (d : ℕ) :
    a (p^(d+1)) ≡ a p [MOD p^4] := by
  induction d with
  | zero => simp [Nat.ModEq]
  | succ d ih =>
    rw [pow_succ' p (d+1)]
    exact (descend hp hp5 (pow_pos hp.pos _) (dvd_pow_self p (by omega : d+1 ≠ 0))).trans ih

private def binom (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => binom n k * (n - k) / (k + 1)

private lemma binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [binom, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private lemma certificate :
    ((List.range 300).all fun i =>
       let p := i + 301
       (p.minFac != p) || (binom (4*p) p / 4) % (p^4) != 1) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p e hlo hhi hp h5 he h
  have hdiv : p^4 ∣ (p^e)^3 := by
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  have hs := descendPow hp h5 (e-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ e)] at hs
  have hpmod : a p ≡ 1 [MOD p^4] := hs.symm.trans (h.of_dvd hdiv)
  have hp4 : 1 < p^4 := lt_of_lt_of_le (by decide : 1 < 5^4) (Nat.pow_le_pow_left h5 _)
  have hcheck := (List.all_eq_true.mp certificate) (p-301) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel (by omega : 301 ≤ p), hp.minFac_eq, binom_eq, bne_self_eq_false,
    Bool.false_or, bne_iff_ne] at hcheck
  apply hcheck
  change a p % (p^4) = 1 % (p^4) at hpmod
  rwa [Nat.mod_eq_of_lt hp4] at hpmod
