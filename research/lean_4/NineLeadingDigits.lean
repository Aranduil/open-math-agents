import OMAReductions.R_oeis_a395429_R1
import Mathlib

/-! Disproof of the first conjecture in OEIS A395429. The five bases
1, 2, 4, 5 and 8 already have a repeated leading digit at every exponent n>1.
The earlier disproof of the full conjunction uses its second conjecture. -/

namespace NineLeadingDigits

open OMA.S_oeis_a395429

private theorem leading_scaled {a d e : ℕ} {u : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 9)
    (ha : (a:ℝ) = u*(10:ℝ)^e) (hlo : (d:ℝ) ≤ u) (hhi : u < (d:ℝ)+1) :
    leading a = d := by
  have ht : (0:ℝ) < 10^e := by positivity
  have low : d*10^e ≤ a := by
    exact_mod_cast (show (d:ℝ)*10^e ≤ (a:ℝ) by rw [ha]; gcongr)
  have high : a < (d+1)*10^e := by
    exact_mod_cast (show (a:ℝ) < ((d:ℝ)+1)*10^e by rw [ha]; gcongr)
  have lo : 10^e ≤ a := by
    simpa using (show 1*10^e ≤ d*10^e by gcongr).trans low
  have hi : a < 10^(e+1) := by
    rw [pow_succ, Nat.mul_comm]
    exact high.trans_le (Nat.mul_le_mul_right _ (by omega))
  unfold leading
  rw [Nat.log_eq_of_pow_le_of_lt_pow lo hi]
  exact Nat.div_eq_of_lt_le low high

private theorem region {n : ℕ} (hn : 1 < n) :
    ∃ (j k : ℕ) (u : ℝ), 1 ≤ u ∧ u < 10 ∧ u ≠ 2 ∧
      (2:ℝ)^n = u*10^j ∧ (5:ℝ)^n = (10/u)*10^k := by
  let j := Nat.log 10 (2^n)
  let k := n-j-1
  let u := (2:ℝ)^n/10^j
  have hj : j < n := Nat.log_lt_of_lt_pow (by positivity) (Nat.pow_lt_pow_left (by decide) (by omega))
  have hjk : n = j+1+k := by dsimp [k]; omega
  have ht : (0:ℝ) < 10^j := by positivity
  have hu : (2:ℝ)^n = u*(10:ℝ)^j := by dsimp [u]; field_simp
  have lo : 1 ≤ u := by
    apply (le_div_iff₀ ht).mpr
    simpa [j] using (show (10:ℝ)^Nat.log 10 (2^n) ≤ 2^n by exact_mod_cast Nat.pow_log_le_self 10 (by positivity : 2^n ≠ 0))
  have hi : u < 10 := by
    apply (div_lt_iff₀ ht).mpr
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) (2^n)
    simpa [j, pow_succ, mul_comm] using (show (2:ℝ)^n < (10:ℝ)^(Nat.log 10 (2^n)+1) by exact_mod_cast this)
  have hnot : u ≠ 2 := by
    intro he
    rw [he] at hu
    have eq : (2:ℕ)^n = 2*10^j := by exact_mod_cast hu
    cases hj0 : j with
    | zero =>
      have h := eq
      rw [hj0] at h
      have hh : (2:ℕ)^n = 2^1 := by simpa using h
      exact (by omega : n ≠ 1) (Nat.pow_right_injective (by decide : 2 ≤ 2) hh)
    | succ m =>
      have dvd : 5 ∣ (2:ℕ)^n := by rw [eq,hj0,pow_succ]; exact ⟨4*10^m,by ring⟩
      exact (by decide : ¬5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow dvd)
  refine ⟨j,k,u,lo,hi,hnot,hu,?_⟩
  have he : (u*(10:ℝ)^j)*5^n = (10:ℝ)^j*10*10^k := by
    rw [← hu, ← mul_pow]
    norm_num
    conv_lhs => rw [hjk, pow_add, pow_succ]
  have hc : u*(5:ℝ)^n = 10*10^k := by
    apply mul_right_cancel₀ ht.ne'
    calc
      _ = (u*10^j)*5^n := by ring
      _ = _ := he
      _ = _ := by ring
  field_simp [show u ≠ 0 by linarith]
  linarith

theorem no_nine : ¬ OMA.R_oeis_a395429_R1.H1 := by
  rintro ⟨n, hn, hinj⟩
  obtain ⟨j,k,u,lo,hi,hnot,two,five⟩ := region hn
  have hu : 0 < u := by linarith
  have four : (4:ℝ)^n = u^2*10^(2*j) := by
    rw [show (4:ℝ)^n = ((2:ℝ)^n)^2 by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num]
    rw [two, mul_pow, ← pow_mul, Nat.mul_comm j 2]
  have four' : (4:ℝ)^n = (u^2/10)*10^(2*j+1) := by rw [four,pow_succ]; ring
  have eight : (8:ℝ)^n = (u^3/10)*10^(3*j+1) := by
    rw [show (8:ℝ)^n = ((2:ℝ)^n)^3 by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num]
    rw [two, mul_pow, ← pow_mul, Nat.mul_comm j 3, pow_succ]; ring
  have d2 (d : ℕ) (h1 : 1 ≤ d) (h9 : d ≤ 9) (ha : (d:ℝ) ≤ u) (hb : u < (d:ℝ)+1) :
      leading (2^n) = d := leading_scaled h1 h9 (by exact_mod_cast two) ha hb
  have d5 (d : ℕ) (h1 : 1 ≤ d) (h9 : d ≤ 9) (ha : (d:ℝ)*u ≤ 10) (hb : 10 < ((d:ℝ)+1)*u) :
      leading (5^n) = d := leading_scaled h1 h9 (by exact_mod_cast five)
        ((le_div_iff₀ hu).mpr ha) ((div_lt_iff₀ hu).mpr hb)
  have d8 (d : ℕ) (h1 : 1 ≤ d) (h9 : d ≤ 9) (ha : (d:ℝ)*10 ≤ u^3) (hb : u^3 < ((d:ℝ)+1)*10) :
      leading (8^n) = d := leading_scaled h1 h9 (by exact_mod_cast eight)
        ((le_div_iff₀ (by norm_num)).mpr ha) ((div_lt_iff₀ (by norm_num)).mpr hb)
  have one : leading (1^n) = 1 := by simp [leading]
  have clash {i m : ℕ} (hi : i ∈ Set.Icc 1 9) (hm : m ∈ Set.Icc 1 9)
      (hd : i ≠ m) (he : leading (i^n) = leading (m^n)) : False := hd (hinj hi hm he)
  by_cases a : u < 2
  · exact clash (by decide) (by decide) (by decide) ((d2 1 (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans one.symm)
  have gt : 2 < u := lt_of_le_of_ne (le_of_not_gt a) (Ne.symm hnot)
  by_cases b : u < 11/5
  · have g4 : leading (4^n) = 4 := by
      apply leading_scaled (by decide) (by decide) (by exact_mod_cast four)
      · norm_num
        nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) gt.le]
      · norm_num
        nlinarith [mul_self_lt_mul_self hu.le b]
    have g5 := d5 4 (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)
    exact clash (by decide) (by decide) (by decide) (g4.trans g5.symm)
  by_cases c : u < 5/2
  · have lb : (11/5:ℝ)^3 ≤ u^3 := by gcongr; linarith
    have ub : u^3 < (5/2:ℝ)^3 := by gcongr
    have g8 := d8 1 (by decide) (by decide) (by norm_num at lb ⊢; linarith) (by norm_num at ub ⊢; linarith)
    exact clash (by decide) (by decide) (by decide) (g8.trans one.symm)
  by_cases f : u < 3
  · have lb : (5/2:ℝ)^3 ≤ u^3 := by gcongr; linarith
    have ub : u^3 < (3:ℝ)^3 := by gcongr
    have g2 := d2 2 (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)
    by_cases h : u^3 < 20
    · have g8 := d8 1 (by decide) (by decide) (by norm_num at lb ⊢; linarith) (by norm_num; linarith)
      exact clash (by decide) (by decide) (by decide) (g8.trans one.symm)
    · have g8 := d8 2 (by decide) (by decide) (by norm_num; linarith) (by norm_num at ub ⊢; linarith)
      exact clash (by decide) (by decide) (by decide) (g8.trans g2.symm)
  by_cases g : u ≤ 10/3
  · have g2 := d2 3 (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)
    have g5 := d5 3 (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)
    exact clash (by decide) (by decide) (by decide) (g2.trans g5.symm)
  by_cases h : u ≤ 5
  · have lb : (10/3:ℝ)^2 ≤ u^2 := by gcongr; linarith
    have ub : u^2 ≤ (5:ℝ)^2 := by gcongr
    have g5 := d5 2 (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)
    by_cases i : u^2 < 20
    · have g4 : leading (4^n) = 1 := leading_scaled (by decide) (by decide) (by exact_mod_cast four')
        (by norm_num at lb ⊢; linarith) (by norm_num; linarith)
      exact clash (by decide) (by decide) (by decide) (g4.trans one.symm)
    · have g4 : leading (4^n) = 2 := leading_scaled (by decide) (by decide) (by exact_mod_cast four')
        (by norm_num; linarith) (by norm_num at ub ⊢; linarith)
      exact clash (by decide) (by decide) (by decide) (g4.trans g5.symm)
  · have g5 := d5 1 (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)
    exact clash (by decide) (by decide) (by decide) (g5.trans one.symm)

def initialDigits (n m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).image (fun b => leading (b^n))

/-- The extra base 10 repeats the digit from base 1. Hence ten bases still
cannot cover all nine digits when n>1. -/
theorem ten_do_not_cover {n : ℕ} (hn : 1 < n) :
    ¬ Finset.Icc 1 9 ⊆ initialDigits n 10 := by
  intro h
  have one : leading (1^n) = 1 := by simp [leading]
  have ten : leading (10^n) = 1 := leading_scaled (by decide) (by decide)
    (show (((10:ℕ)^n:ℕ):ℝ) = 1*10^n by norm_num) (by norm_num) (by norm_num)
  have incl : initialDigits n 10 ⊆ initialDigits n 9 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    by_cases hten : i = 10
    · subst i
      exact Finset.mem_image.mpr ⟨1,by decide,one.trans ten.symm⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨hl,by omega⟩,rfl⟩
  have full : Finset.Icc 1 9 ⊆ initialDigits n 9 := fun _ hx => incl (h hx)
  have eq : (initialDigits n 9).card = (Finset.Icc 1 9).card :=
    le_antisymm Finset.card_image_le (Finset.card_le_card full)
  have inj := Finset.card_image_iff.mp eq
  exact no_nine ⟨n,hn,by simpa using inj⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
/-- At exponent 2066 all nine digits occur in the first eleven bases.
This and the preceding theorem prove that 11 is the sharp minimum after n=1. -/
theorem eleven_cover_2066 : Finset.Icc 1 9 ⊆ initialDigits 2066 11 := by decide

#print axioms no_nine
#print axioms ten_do_not_cover
#print axioms eleven_cover_2066

end NineLeadingDigits
