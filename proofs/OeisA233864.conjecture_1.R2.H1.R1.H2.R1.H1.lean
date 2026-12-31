import OMAReductions.R_OeisA233864_conjecture_1_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

-- Step OeisA233864.conjecture_1.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA233864.conjecture_1.R2.H1.R1.H2.R1
-- Credit: @benfavre
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/509e2ee889b1b7c8caab5ae0e52332c07d4b6190/proofs/OeisA233864.conjecture_1.R2.H1.R1.H2.R1.H1.lean

namespace OMA.S_OeisA233864_R2_H1_R1_H2_R1_H1

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel fuel ((a * a) % m) (e / 2) m
      if e % 2 = 1 then (h * a) % m else h

private lemma powModFuel_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel → powModFuel fuel a e m = a ^ e % m
  | 0, _, e, _, hf => by
    have he : e = 0 := by omega
    simp [powModFuel, he]
  | fuel + 1, a, e, m, hf => by
    simp only [powModFuel]
    split_ifs with he hodd
    · simp [he]
    · have hf' : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at hf
        omega
      rw [powModFuel_eq fuel ((a * a) % m) (e / 2) m hf']
      have heq : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [heq, pow_succ, pow_mul, pow_two]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod (a * a) (e / 2) m, ← Nat.mul_mod]
    · have hf' : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at hf
        omega
      rw [powModFuel_eq fuel ((a * a) % m) (e / 2) m hf']
      have heq : e = 2 * (e / 2) := by omega
      conv_rhs => rw [heq, pow_mul, pow_two]
      rw [Nat.pow_mod (a * a) (e / 2) m]

private def powMod (a e m : ℕ) : ℕ := powModFuel 64 a e m

private lemma powMod_eq (a e m : ℕ) (he : e < 18446744073709551616) : powMod a e m = a ^ e % m :=
  powModFuel_eq 64 a e m he

private def noDivFuel : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p, d =>
    if p < d * d then true
    else if p % d == 0 then false
    else noDivFuel fuel p (d + 1)

private lemma noDivFuel_spec :
    ∀ (fuel p d : ℕ), 2 ≤ d → noDivFuel fuel p d = true →
      ∀ k : ℕ, d ≤ k → k * k ≤ p → ¬ k ∣ p
  | 0, _, _, _, hnd => by simp [noDivFuel] at hnd
  | fuel + 1, p, d, hd, hnd => by
    simp only [noDivFuel] at hnd
    split_ifs at hnd with h1 h2
    · intro k hdk hkk
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · intro k hdk hkk hdiv
      rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
      · exact h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdiv))
      · exact noDivFuel_spec fuel p (d + 1) (by omega) hnd k (by omega) hkk hdiv

private def noDiv (p : ℕ) : Bool := noDivFuel 105 p 2

private lemma prime_of_noDiv (p : ℕ) (hp2 : 2 ≤ p) (hnd : noDiv p = true) : p.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun k hk2 hkp hdiv => ?_⟩
  rcases le_or_gt (k * k) p with hle | hgt
  · exact noDivFuel_spec 105 p 2 (by decide) hnd k hk2 hle hdiv
  · obtain ⟨q, hq⟩ := hdiv
    have hq2 : 2 ≤ q := by
      by_contra h
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> nlinarith
    have hqq : q * q ≤ p := by nlinarith
    exact noDivFuel_spec 105 p 2 (by decide) hnd q hq2 hqq ⟨k, by linarith⟩

private inductive Pratt : Type
  | small (p : ℕ)
  | lucas (p a : ℕ) (facs : List (Pratt × ℕ))

private def Pratt.val : Pratt → ℕ
  | .small p => p
  | .lucas p _ _ => p

private def prodPow : List (Pratt × ℕ) → ℕ
  | [] => 1
  | (c, e) :: rest => c.val ^ e * prodPow rest

private def checkPratt : Pratt → Bool
  | .small p => decide (2 ≤ p) && noDiv p
  | .lucas p a facs =>
    decide (2 < p ∧ p < 18446744073709551616) &&
    (powMod a (p - 1) p == 1) &&
    (prodPow facs == p - 1) &&
    checkFacs p a facs
where
  checkFacs (p a : ℕ) : List (Pratt × ℕ) → Bool
    | [] => true
    | (c, e) :: rest =>
      decide (1 ≤ e ∧ c.val < p) &&
      (powMod a ((p - 1) / c.val) p != 1) &&
      checkPratt c &&
      checkFacs p a rest

private lemma mem_of_dvd_prodPow {r : ℕ} (hr : r.Prime) :
    ∀ (facs : List (Pratt × ℕ)),
      (∀ x ∈ facs, x.1.val.Prime) →
      r ∣ prodPow facs →
      ∃ x ∈ facs, r = x.1.val
  | [], _, hdvd => by
    simp [prodPow] at hdvd
    exact absurd hdvd hr.ne_one
  | (c, e) :: rest, hpr, hdvd => by
    simp only [prodPow] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hrc : r ∣ c.val := hr.dvd_of_dvd_pow h1
      have hcpr : c.val.Prime := hpr (c, e) (List.mem_cons_self ..)
      rcases hcpr.eq_one_or_self_of_dvd r hrc with h | h
      · exact absurd h hr.ne_one
      · exact ⟨(c, e), List.mem_cons_self .., h⟩
    · obtain ⟨x, hx, hrx⟩ := mem_of_dvd_prodPow hr rest (fun y hy => hpr y (List.mem_cons_of_mem _ hy)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

private lemma checkFacs_spec (p a : ℕ) :
    ∀ (facs : List (Pratt × ℕ)), checkPratt.checkFacs p a facs = true →
      ∀ x ∈ facs, x.1.val < p ∧ checkPratt x.1 = true ∧ powMod a ((p - 1) / x.1.val) p ≠ 1
  | [], _ => fun _ hx => by simp at hx
  | (c, e) :: rest, h => by
    simp only [checkPratt.checkFacs, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact ⟨h.1.1.1.2, h.1.2, h.1.1.2⟩
    · exact checkFacs_spec p a rest h.2 x hxtl

private lemma prime_of_checkPratt : ∀ (n : ℕ) (c : Pratt), c.val = n → checkPratt c = true → n.Prime := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hcn h
    cases c with
    | small p =>
      simp only [Pratt.val] at hcn
      subst hcn
      simp only [checkPratt, Bool.and_eq_true, decide_eq_true_eq] at h
      exact prime_of_noDiv p h.1 h.2
    | lucas p a facs =>
      simp only [Pratt.val] at hcn
      subst hcn
      simp only [checkPratt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨hp2, hplt⟩, hpow1⟩, hprod⟩, hfacs⟩
      have hfs := checkFacs_spec p a facs hfacs
      have hpr_all : ∀ x ∈ facs, x.1.val.Prime := fun x hx =>
        ih x.1.val (hfs x hx).1 x.1 rfl (hfs x hx).2.1
      have hpow_zmod : (a : ZMod p) ^ (p - 1) = 1 := by
        have hm : a ^ (p - 1) % p = 1 % p := by
          rw [← powMod_eq a (p - 1) p (by omega), hpow1, Nat.mod_eq_of_lt (by omega)]
        have hcast := (ZMod.natCast_eq_natCast_iff' (a ^ (p - 1)) 1 p).mpr hm
        simpa using hcast
      refine lucas_primality p (a : ZMod p) hpow_zmod ?_
      intro q hq hdvd hbad
      rw [← hprod] at hdvd
      obtain ⟨x, hx, rfl⟩ := mem_of_dvd_prodPow hq facs hpr_all hdvd
      have hne := (hfs x hx).2.2
      have hcast : ((a ^ ((p - 1) / x.1.val) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        simpa using hbad
      have hmod := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / x.1.val)) 1 p).mp hcast
      have hdiv_lt : (p - 1) / x.1.val < 18446744073709551616 :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      rw [← powMod_eq a ((p - 1) / x.1.val) p hdiv_lt, Nat.mod_eq_of_lt (by omega)] at hmod
      exact hne hmod

private def q0 : ℕ := 3999999999999999887
private def certQ0 : Pratt := Pratt.lucas 3999999999999999887 5 [(Pratt.small 2, 1), (Pratt.small 11, 1), (Pratt.lucas 181818181818181813 5 [(Pratt.small 2, 2), (Pratt.small 3, 1), (Pratt.small 29, 1), (Pratt.lucas 192631 3 [(Pratt.small 2, 1), (Pratt.small 3, 1), (Pratt.small 5, 1), (Pratt.small 6421, 1)], 1), (Pratt.lucas 2712263549 2 [(Pratt.small 2, 2), (Pratt.small 157, 1), (Pratt.lucas 4318891 2 [(Pratt.small 2, 1), (Pratt.small 3, 1), (Pratt.small 5, 1), (Pratt.small 19, 1), (Pratt.small 7577, 1)], 1)], 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq0_prime : q0.Prime :=
  prime_of_checkPratt q0 certQ0 rfl (by decide)

private def q1 : ℕ := 3999999999999999883
private def certQ1 : Pratt := Pratt.lucas 3999999999999999883 2 [(Pratt.small 2, 1), (Pratt.small 3, 1), (Pratt.small 19, 1), (Pratt.small 157, 1), (Pratt.small 547, 1), (Pratt.lucas 25657 5 [(Pratt.small 2, 3), (Pratt.small 3, 1), (Pratt.small 1069, 1)], 1), (Pratt.lucas 15924371 2 [(Pratt.small 2, 1), (Pratt.small 5, 1), (Pratt.small 7, 1), (Pratt.small 11, 1), (Pratt.lucas 20681 3 [(Pratt.small 2, 3), (Pratt.small 5, 1), (Pratt.small 11, 1), (Pratt.small 47, 1)], 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq1_prime : q1.Prime :=
  prime_of_checkPratt q1 certQ1 rfl (by decide)

private def q2 : ℕ := 3999999999999999791
private def certQ2 : Pratt := Pratt.lucas 3999999999999999791 11 [(Pratt.small 2, 1), (Pratt.small 5, 1), (Pratt.lucas 399999999999999979 2 [(Pratt.small 2, 1), (Pratt.small 3, 3), (Pratt.small 23, 1), (Pratt.small 211, 1), (Pratt.lucas 239851 3 [(Pratt.small 2, 1), (Pratt.small 3, 2), (Pratt.small 5, 2), (Pratt.small 13, 1), (Pratt.small 41, 1)], 1), (Pratt.lucas 6363769 7 [(Pratt.small 2, 3), (Pratt.small 3, 1), (Pratt.lucas 265157 2 [(Pratt.small 2, 2), (Pratt.small 151, 1), (Pratt.small 439, 1)], 1)], 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq2_prime : q2.Prime :=
  prime_of_checkPratt q2 certQ2 rfl (by decide)

private def q3 : ℕ := 3999999999999998689
private def certQ3 : Pratt := Pratt.lucas 3999999999999998689 11 [(Pratt.small 2, 5), (Pratt.small 3, 1), (Pratt.small 1193, 1), (Pratt.lucas 34925956971221 2 [(Pratt.small 2, 2), (Pratt.small 5, 1), (Pratt.small 7, 1), (Pratt.small 149, 1), (Pratt.small 479, 1), (Pratt.lucas 3495413 2 [(Pratt.small 2, 2), (Pratt.small 109, 1), (Pratt.small 8017, 1)], 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq3_prime : q3.Prime :=
  prime_of_checkPratt q3 certQ3 rfl (by decide)

private def q4 : ℕ := 3999999999999999349
private def certQ4 : Pratt := Pratt.lucas 3999999999999999349 6 [(Pratt.small 2, 2), (Pratt.small 3, 6), (Pratt.small 31, 1), (Pratt.small 61, 1), (Pratt.small 283, 1), (Pratt.small 491, 1), (Pratt.lucas 5220511 6 [(Pratt.small 2, 1), (Pratt.small 3, 1), (Pratt.small 5, 1), (Pratt.lucas 174017 3 [(Pratt.small 2, 6), (Pratt.small 2719, 1)], 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq4_prime : q4.Prime :=
  prime_of_checkPratt q4 certQ4 rfl (by decide)

private def q5 : ℕ := 3999999999999996323
private def certQ5 : Pratt := Pratt.lucas 3999999999999996323 2 [(Pratt.small 2, 1), (Pratt.small 11, 1), (Pratt.small 47, 1), (Pratt.lucas 1674949 2 [(Pratt.small 2, 2), (Pratt.small 3, 1), (Pratt.small 11, 1), (Pratt.lucas 12689 3 [(Pratt.small 2, 4), (Pratt.small 13, 1), (Pratt.small 61, 1)], 1)], 1), (Pratt.lucas 2309605817 3 [(Pratt.small 2, 3), (Pratt.small 7, 1), (Pratt.small 5399, 1), (Pratt.small 7639, 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq5_prime : q5.Prime :=
  prime_of_checkPratt q5 certQ5 rfl (by decide)

private def q6 : ℕ := 3999999999999996803
private def certQ6 : Pratt := Pratt.lucas 3999999999999996803 2 [(Pratt.small 2, 1), (Pratt.small 43, 1), (Pratt.small 199, 1), (Pratt.lucas 233726773401893 2 [(Pratt.small 2, 2), (Pratt.small 109, 1), (Pratt.small 5419, 1), (Pratt.lucas 98924263 3 [(Pratt.small 2, 1), (Pratt.small 3, 1), (Pratt.lucas 16487377 17 [(Pratt.small 2, 4), (Pratt.small 3, 1), (Pratt.small 389, 1), (Pratt.small 883, 1)], 1)], 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq6_prime : q6.Prime :=
  prime_of_checkPratt q6 certQ6 rfl (by decide)

private def q7 : ℕ := 3999999999999993511
private def certQ7 : Pratt := Pratt.lucas 3999999999999993511 3 [(Pratt.small 2, 1), (Pratt.small 3, 1), (Pratt.small 5, 1), (Pratt.lucas 105733 6 [(Pratt.small 2, 2), (Pratt.small 3, 3), (Pratt.small 11, 1), (Pratt.small 89, 1)], 1), (Pratt.lucas 1261038023449 11 [(Pratt.small 2, 3), (Pratt.small 3, 1), (Pratt.small 7, 1), (Pratt.small 3659, 1), (Pratt.lucas 2051429 2 [(Pratt.small 2, 2), (Pratt.small 37, 1), (Pratt.small 83, 1), (Pratt.small 167, 1)], 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq7_prime : q7.Prime :=
  prime_of_checkPratt q7 certQ7 rfl (by decide)

private def q8 : ℕ := 3999999999999999581
private def certQ8 : Pratt := Pratt.lucas 3999999999999999581 7 [(Pratt.small 2, 2), (Pratt.small 5, 1), (Pratt.small 13, 1), (Pratt.small 1997, 1), (Pratt.lucas 7703863487539 3 [(Pratt.small 2, 1), (Pratt.small 3, 1), (Pratt.small 61, 1), (Pratt.lucas 32117 2 [(Pratt.small 2, 2), (Pratt.small 7, 1), (Pratt.small 31, 1), (Pratt.small 37, 1)], 1), (Pratt.lucas 655379 2 [(Pratt.small 2, 1), (Pratt.lucas 327689 3 [(Pratt.small 2, 3), (Pratt.lucas 40961 3 [(Pratt.small 2, 13), (Pratt.small 5, 1)], 1)], 1)], 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq8_prime : q8.Prime :=
  prime_of_checkPratt q8 certQ8 rfl (by decide)

private def q9 : ℕ := 3999999999999999691
private def certQ9 : Pratt := Pratt.lucas 3999999999999999691 3 [(Pratt.small 2, 1), (Pratt.small 3, 2), (Pratt.small 5, 1), (Pratt.small 29, 1), (Pratt.small 41, 1), (Pratt.lucas 37379684141669 2 [(Pratt.small 2, 2), (Pratt.small 11, 1), (Pratt.small 389, 1), (Pratt.lucas 18913 7 [(Pratt.small 2, 5), (Pratt.small 3, 1), (Pratt.small 197, 1)], 1), (Pratt.lucas 115471 6 [(Pratt.small 2, 1), (Pratt.small 3, 2), (Pratt.small 5, 1), (Pratt.small 1283, 1)], 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq9_prime : q9.Prime :=
  prime_of_checkPratt q9 certQ9 rfl (by decide)

private def q10 : ℕ := 3999999999999999551
private def certQ10 : Pratt := Pratt.lucas 3999999999999999551 19 [(Pratt.small 2, 1), (Pratt.small 5, 2), (Pratt.small 23, 1), (Pratt.small 2287, 1), (Pratt.lucas 124897 5 [(Pratt.small 2, 5), (Pratt.small 3, 1), (Pratt.small 1301, 1)], 1), (Pratt.lucas 12177103 29 [(Pratt.small 2, 1), (Pratt.small 3, 1), (Pratt.small 7, 1), (Pratt.small 383, 1), (Pratt.small 757, 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq10_prime : q10.Prime :=
  prime_of_checkPratt q10 certQ10 rfl (by decide)

private def q11 : ℕ := 3999999999999999223
private def certQ11 : Pratt := Pratt.lucas 3999999999999999223 3 [(Pratt.small 2, 1), (Pratt.small 3, 2), (Pratt.small 131, 1), (Pratt.lucas 579613 2 [(Pratt.small 2, 2), (Pratt.small 3, 1), (Pratt.small 11, 1), (Pratt.small 4391, 1)], 1), (Pratt.lucas 2926699093 2 [(Pratt.small 2, 2), (Pratt.small 3, 2), (Pratt.small 67, 1), (Pratt.small 193, 1), (Pratt.small 6287, 1)], 1)]
set_option maxRecDepth 10000 in
private lemma hq11_prime : q11.Prime :=
  prime_of_checkPratt q11 certQ11 rfl (by decide)

private def getQ : ℕ → ℕ
  | 0 => q0
  | 1 => q1
  | 2 => q2
  | 3 => q3
  | 4 => q4
  | 5 => q5
  | 6 => q6
  | 7 => q7
  | 8 => q8
  | 9 => q9
  | 10 => q10
  | 11 => q11
  | _ => 2

private lemma getQ_prime : ∀ (idx : ℕ), idx < 12 → (getQ idx).Prime
  | 0, _ => hq0_prime
  | 1, _ => hq1_prime
  | 2, _ => hq2_prime
  | 3, _ => hq3_prime
  | 4, _ => hq4_prime
  | 5, _ => hq5_prime
  | 6, _ => hq6_prime
  | 7, _ => hq7_prime
  | 8, _ => hq8_prime
  | 9, _ => hq9_prime
  | 10, _ => hq10_prime
  | 11, _ => hq11_prime
  | _ + 12, h => by omega

private def checkEntry (t : ℕ) (e : ℕ × ℕ) : Bool :=
  let (p, idx) := e
  decide (2 ≤ p ∧ idx < 12) && (p + getQ idx == t) && noDiv p

private def checkEntries : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | t, e :: rest => checkEntry t e && checkEntries (t + 4) rest

private lemma checkEntries_spec :
    ∀ (L : List (ℕ × ℕ)) (t k : ℕ),
      checkEntries t L = true → k < L.length →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = t + 4 * k
  | [], _, _, _, hk => by simp at hk
  | (p, idx) :: rest, t, 0, h, _ => by
    simp only [checkEntries, checkEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨p, getQ idx, prime_of_noDiv p h.1.1.1.1 h.1.2, getQ_prime idx h.1.1.1.2, by simpa using h.1.1.2⟩
  | _ :: rest, t, k + 1, h, hk => by
    simp only [checkEntries, Bool.and_eq_true] at h
    have hk' : k < rest.length := by simpa using hk
    have hrec := checkEntries_spec rest (t + 4) k h.2 hk'
    have hshift : t + 4 + 4 * k = t + 4 * (k + 1) := by omega
    simpa [hshift] using hrec

private def block0 : List (ℕ × ℕ) := [
  (211, 2), (3203, 6), (127, 1), (127, 0), (131, 0),
  (139, 1), (139, 0), (239, 2), (151, 1), (151, 0),
  (251, 2), (163, 1), (163, 0), (167, 0), (709, 4),
  (179, 1), (179, 0), (1381, 3), (191, 1), (191, 0),
  (199, 1), (199, 0), (3767, 5), (211, 1), (211, 0),
  (311, 2), (223, 1), (223, 0), (227, 0), (1429, 3),
  (239, 1), (239, 0), (6619, 7), (251, 1), (251, 0),
  (1453, 3), (263, 1), (263, 0), (271, 1), (271, 0),
  (3359, 6), (283, 1), (283, 0), (383, 2), (1489, 3),
  (1493, 3), (3863, 5), (307, 1), (307, 0), (311, 0)
]

private lemma block0_ok : checkEntries 4000000000000000002 block0 = true := by decide

private def block1 : List (ℕ × ℕ) := [
  (853, 4), (857, 4), (419, 2), (331, 1), (331, 0),
  (431, 2), (877, 4), (347, 1), (347, 0), (1549, 3),
  (359, 1), (359, 0), (367, 1), (367, 0), (467, 2),
  (379, 1), (379, 0), (383, 0), (6763, 7), (487, 2),
  (491, 2), (1597, 3), (499, 2), (503, 2), (1609, 3),
  (419, 1), (419, 0), (1621, 3), (431, 1), (431, 0),
  (439, 1), (439, 0), (443, 0), (6823, 7), (547, 2),
  (4019, 5), (463, 1), (463, 0), (467, 0), (1669, 3),
  (479, 1), (479, 0), (487, 1), (487, 0), (491, 0),
  (499, 1), (499, 0), (503, 0), (6883, 7), (607, 2)
]

private lemma block1_ok : checkEntries 4000000000000000202 block1 = true := by decide

private def block2 : List (ℕ × ℕ) := [
  (4079, 5), (523, 1), (523, 0), (4091, 5), (1069, 4),
  (631, 2), (3623, 6), (547, 1), (547, 0), (647, 2),
  (1753, 3), (563, 1), (563, 0), (571, 1), (571, 0),
  (4139, 5), (1777, 3), (587, 1), (587, 0), (1789, 3),
  (599, 1), (599, 0), (607, 1), (607, 0), (947, 10),
  (619, 1), (619, 0), (719, 2), (631, 1), (631, 0),
  (3719, 6), (643, 1), (643, 0), (647, 0), (7027, 7),
  (659, 1), (659, 0), (1861, 3), (4231, 5), (977, 8),
  (1873, 3), (683, 1), (683, 0), (691, 1), (691, 0),
  (4259, 5), (1237, 4), (1901, 3), (4271, 5), (1249, 4)
]

private lemma block2_ok : checkEntries 4000000000000000402 block2 = true := by decide

private def block3 : List (ℕ × ℕ) := [
  (719, 1), (719, 0), (727, 1), (727, 0), (827, 2),
  (739, 1), (739, 0), (743, 0), (751, 1), (751, 0),
  (1061, 8), (1297, 4), (859, 2), (863, 2), (967, 9),
  (1973, 3), (3863, 6), (787, 1), (787, 0), (887, 2),
  (1993, 3), (1997, 3), (1109, 8), (811, 1), (811, 0),
  (911, 2), (823, 1), (823, 0), (827, 0), (2029, 3),
  (839, 1), (839, 0), (1381, 4), (3931, 6), (947, 2),
  (859, 1), (859, 0), (863, 0), (7243, 7), (967, 2),
  (971, 2), (883, 1), (883, 0), (887, 0), (2089, 3),
  (991, 2), (4463, 5), (907, 1), (907, 0), (911, 0)
]

private lemma block3_ok : checkEntries 4000000000000000602 block3 = true := by decide

private def block4 : List (ℕ × ℕ) := [
  (919, 1), (919, 0), (1019, 2), (1123, 9), (2129, 3),
  (1031, 2), (2137, 3), (947, 1), (947, 0), (1489, 4),
  (1051, 2), (4523, 5), (967, 1), (967, 0), (971, 0),
  (7351, 7), (983, 1), (983, 0), (991, 1), (991, 0),
  (1091, 2), (1663, 11), (4567, 5), (1103, 2), (1549, 4),
  (1019, 1), (1019, 0), (2221, 3), (1031, 1), (1031, 0),
  (1039, 1), (1039, 0), (4127, 6), (1051, 1), (1051, 0),
  (1151, 2), (1063, 1), (1063, 0), (1163, 2), (2269, 3),
  (1171, 2), (4643, 5), (1087, 1), (1087, 0), (1091, 0),
  (2293, 3), (1103, 1), (1103, 0), (1303, 9), (2309, 3)
]

private lemma block4_ok : checkEntries 4000000000000000802 block4 = true := by decide

private def block5 : List (ℕ × ℕ) := [
  (4679, 5), (1123, 1), (1123, 0), (1223, 2), (1669, 4),
  (1231, 2), (4703, 5), (2341, 3), (1151, 1), (1151, 0),
  (1693, 4), (1163, 1), (1163, 0), (1171, 1), (1171, 0),
  (4259, 6), (2377, 3), (1187, 1), (1187, 0), (2389, 3),
  (1291, 2), (4283, 6), (1741, 4), (1303, 2), (1307, 2),
  (1753, 4), (1223, 1), (1223, 0), (1231, 1), (1231, 0),
  (4799, 5), (2437, 3), (2441, 3), (1553, 8), (1789, 4),
  (1259, 1), (1259, 0), (1801, 4), (4831, 5), (1367, 2),
  (1279, 1), (1279, 0), (1283, 0), (1291, 1), (1291, 0),
  (1601, 8), (1303, 1), (1303, 0), (1307, 0), (7687, 7)
]

private lemma block5_ok : checkEntries 4000000000000001002 block5 = true := by decide

end OMA.S_OeisA233864_R2_H1_R1_H2_R1_H1

open OMA.S_OeisA233864_R2_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H2_R1.H1 := by
  intro n hgt hle _hcomp
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
  have part {L : List (ℕ × ℕ)} {t : ℕ} (j : ℕ) (h : checkEntries t L = true)
      (len : L.length = 50) (hj : j < 50) (e : t + 4 * j = 2 * (2 * n - 1)) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * (2 * n - 1) := by
    simpa only [e] using checkEntries_spec L t j h (by rwa [len])
  by_cases h0 : k < 50
  · exact part k block0_ok rfl h0 (by omega)
  by_cases h1 : k < 100
  · exact part (k - 50) block1_ok rfl (by omega) (by omega)
  by_cases h2 : k < 150
  · exact part (k - 100) block2_ok rfl (by omega) (by omega)
  by_cases h3 : k < 200
  · exact part (k - 150) block3_ok rfl (by omega) (by omega)
  by_cases h4 : k < 250
  · exact part (k - 200) block4_ok rfl (by omega) (by omega)
  · exact part (k - 250) block5_ok rfl (by omega) (by omega)
