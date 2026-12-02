import OMAReductions.R_oeis_a182750_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Credit: @Aranduil
namespace OMA.R_oeis_a182750_R1_H3_R1

/-- Dusart, Estimates of Some Functions Over Primes without R.H.,
Proposition 6.8, https://arxiv.org/pdf/1002.0442#page=8. -/
def H2 : Prop :=
  ∀ x : ℝ, 396738 < x → ∃ q : ℕ, q.Prime ∧ x < q ∧
    (q : ℝ) ≤ x*(1+1/(25*(Real.log x)^2))

theorem log_ten_gt_two : (2 : ℝ) < Real.log 10 := by
  have he := Real.exp_one_lt_three
  have he2 : Real.exp 2 < 10 := by
    rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, mul_self_lt_mul_self (Real.exp_pos 1).le he]
  simpa using Real.log_lt_log (Real.exp_pos 2) he2

/-- Enlarge a fixed base by a fresh prime power and land in the exact requested digit interval. -/
theorem prime_interval (gap : H2) {n p d B : ℕ}
    (hn : n = p*d) (hp : 5 ≤ p) (hpd : p ≤ d) (hd : 8 ≤ d)
    (hB : 0 < B) (hsize : B^4 ≤ 10^n) :
    ∃ q : ℕ, q.Prime ∧ d < q ∧ 10^(n-1) ≤ B*q^(p-1) ∧ B*q^(p-1) < 10^n := by
  have hnr : (n : ℝ) = p*d := by exact_mod_cast hn
  have hpr : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hdr : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hpdr : (p : ℝ) ≤ d := by exact_mod_cast hpd
  have hnp : 1 ≤ n := by subst n; exact Nat.mul_pos (by omega) (by omega)
  have hnC : ((n-1 : ℕ) : ℝ) = n-1 := by rw [Nat.cast_sub hnp]; norm_num
  have hpC : ((p-1 : ℕ) : ℝ) = p-1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hp1 : (0 : ℝ) < p-1 := by linarith
  have lt10 := log_ten_gt_two
  have hsizeR : (B : ℝ)^4 ≤ 10^(n:ℕ) := by exact_mod_cast hsize
  have logsize := Real.log_le_log (by positivity : 0 < (B : ℝ)^4) hsizeR
  rw [Real.log_pow, Real.log_pow] at logsize
  norm_num only [Nat.cast_ofNat] at logsize
  let L : ℝ := (((n:ℝ)-1)*Real.log 10 - Real.log B) / (p-1)
  have hL : L*((p:ℝ)-1) = ((n:ℝ)-1)*Real.log 10 - Real.log B := by
    dsimp [L]; field_simp
  have hLlower : (3*(d:ℝ)/4)*Real.log 10 ≤ L := by
    dsimp [L]
    apply (le_div_iff₀ hp1).mpr
    rw [hnr] at logsize ⊢
    nlinarith only [logsize, mul_nonneg (show 0 ≤ 3*(d:ℝ)/4-1 by linarith) (show 0 ≤ Real.log 10 by linarith)]
  have hLd : (d:ℝ) ≤ L := le_trans (by nlinarith [mul_nonneg (by positivity : 0 ≤ (d:ℝ)) (by linarith : 0 ≤ Real.log 10 - 2)]) hLlower
  have hLpos : 0 < L := by linarith
  have h6 : (6:ℝ)*Real.log 10 ≤ L := le_trans (by nlinarith [mul_nonneg (show 0 ≤ (d:ℝ)-8 by linarith) (show 0 ≤ Real.log 10 by linarith)]) hLlower
  have h6exp := Real.exp_le_exp.mpr h6
  rw [show (6:ℝ) = (6:ℕ) by norm_num, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ)<10)] at h6exp
  obtain ⟨q,hq,lo,hi⟩ := gap (Real.exp L) (by norm_num at h6exp; linarith)
  rw [Real.log_exp] at hi
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hdqR : (d:ℝ) < q := by linarith [Real.add_one_le_exp L]
  have low := Real.log_lt_log (Real.exp_pos L) lo
  rw [Real.log_exp] at low
  let s : ℝ := 1/(25*L^2)
  have hs : 0 < s := by dsimp [s]; positivity
  change (q:ℝ) ≤ Real.exp L*(1+s) at hi
  have high := Real.log_le_log hqpos hi
  rw [Real.log_mul (Real.exp_pos L).ne' (by positivity), Real.log_exp] at high
  have logstep := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+s)
  have lq : Real.log q ≤ L+s := by linarith
  have step : s*((p:ℝ)-1) < Real.log 10 := by
    dsimp [s]
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity : 0 < 25*L^2)]
    have hLsq : L ≤ L^2 := by nlinarith [mul_nonneg hLpos.le (show 0 ≤ L-1 by linarith)]
    nlinarith only [hLsq, hLd, hpdr, lt10, mul_nonneg (sq_nonneg L) (show 0 ≤ Real.log 10-2 by linarith), hLpos]
  have lowerLog : Real.log (10^(n-1) : ℝ) < Real.log ((B:ℝ)*q^(p-1)) := by
    rw [Real.log_mul hBr.ne' (by positivity), Real.log_pow, Real.log_pow, hnC, hpC]
    nlinarith only [mul_lt_mul_of_pos_right low hp1, hL]
  have upperLog : Real.log ((B:ℝ)*q^(p-1)) < Real.log (10^n : ℝ) := by
    rw [Real.log_mul hBr.ne' (by positivity), Real.log_pow, Real.log_pow, hpC]
    nlinarith only [mul_le_mul_of_nonneg_right lq hp1.le, hL, step]
  have lower : (10^(n-1) : ℝ) < (B:ℝ)*q^(p-1) := by
    by_contra! h; exact lowerLog.not_ge (Real.log_le_log (by positivity) h)
  have upper : (B:ℝ)*q^(p-1) < 10^n := by
    by_contra! h; exact upperLog.not_ge (Real.log_le_log (by positivity) h)
  exact ⟨q,hq,by exact_mod_cast hdqR,by exact_mod_cast lower.le,by exact_mod_cast upper⟩


/-- A base with n/minFac(n) divisors, supported on the prime divisors of n. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬Squarefree n → ¬3 ∣ n →
    ∃ B : ℕ, 0 < B ∧ n ∣ B ∧ B.divisors.card*n.minFac = n ∧ B^4 ≤ 10^n ∧
      ∀ q : ℕ, q.Prime → q ∣ B → q ∣ n

theorem small_prime_power {p q k n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdiff : p ≠ q) (hn : 0 < n) (hdvd : n ∣ p^k)
    (hl : 10^(n-1) ≤ p^k*q^k) (hu : p^k*q^k < 10^n) (hc : (k+1)^2=n) :
    ∃ m : ℕ, n ∣ m ∧ (Nat.digits 10 m).length = n ∧ m.divisors.card = n := by
  have cop := ((Nat.coprime_primes hp hq).mpr hdiff).pow k k
  refine ⟨p^k*q^k,dvd_mul_of_dvd_left hdvd _,OMA.R_oeis_a182750_R1.len_digits hn hl hu,?_⟩
  rw [Nat.Coprime.card_divisors_mul cop, Nat.divisors_prime_pow hp, Nat.divisors_prime_pow hq]
  simpa [sq] using hc

theorem small_class {n p d : ℕ} (hn : n = p*d) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpd : p ≤ d) (hd : d < 8) (hs : ¬Squarefree n) : n=25 ∨ n=49 := by
  have h30 : Squarefree (5*6 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 5 6)).mpr
    ⟨(by norm_num : Nat.Prime 5).prime.squarefree,
     (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr ⟨Nat.prime_two.prime.squarefree,Nat.prime_three.prime.squarefree⟩⟩
  have h35 : Squarefree (5*7 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr
    ⟨(by norm_num : Nat.Prime 5).prime.squarefree,(by norm_num : Nat.Prime 7).prime.squarefree⟩
  have hd5 : 5 ≤ d := by omega
  subst n
  interval_cases d <;> interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (hs h30).elim | exact (hs h35).elim | norm_num at hp

theorem main : H1 → H2 → OMA.R_oeis_a182750_R1.H3 := by
  intro base gap n hn odd hs hthree
  have hn1 : n ≠ 1 := by rintro rfl; exact hs (by simp)
  have hnprime : ¬n.Prime := fun h => hs h.prime.squarefree
  let p := n.minFac
  let d := n/p
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hnd : n = p*d := (Nat.mul_div_cancel' hpn).symm
  have hpd : p ≤ d := Nat.minFac_le_div hn hnprime
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    rcases hp.eq_two_or_odd with h|h
    · exact (odd.not_two_dvd_nat (h ▸ hpn)).elim
    by_contra! hsmall
    have heq : p=3 := by omega
    exact hthree (heq ▸ hpn)
  by_cases hd : 8 ≤ d
  · obtain ⟨B,hB,hdvd,hcard,hsize,hsupport⟩ := base n hn odd hs hthree
    obtain ⟨q,hq,hlq,hl,hu⟩ := prime_interval gap hnd hp5 hpd hd hB hsize
    have qnot : ¬ q ∣ B := by
      intro hqB
      have qn := hsupport q hq hqB
      rw [hnd, hq.dvd_mul] at qn
      rcases qn with h|h
      · have : q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
        omega
      · have := Nat.le_of_dvd (by omega : 0 < d) h
        omega
    have hcop := ((hq.coprime_iff_not_dvd.mpr qnot).symm).pow_right (p-1)
    refine ⟨B*q^(p-1), dvd_mul_of_dvd_left hdvd _,OMA.R_oeis_a182750_R1.len_digits hn hl hu,?_⟩
    rw [Nat.Coprime.card_divisors_mul hcop, Nat.divisors_prime_pow hq,
      Finset.card_map, Finset.card_range, show p-1+1=p by omega]
    exact hcard
  · rcases small_class hnd hp hp5 hpd (by omega) hs with h|h
    · rw [h]
      apply small_prime_power (p:=5) (q:=200003) (k:=4) <;> norm_num
    · rw [h]
      apply small_prime_power (p:=7) (q:=14285717) (k:=6) <;> norm_num

end OMA.R_oeis_a182750_R1_H3_R1
