import OMAReductions.R_oeis_a196778_R1
import Mathlib

-- Step oeis-a196778.R1.H1: for 1 ≤ n ≤ 30 an explicit k < n and signs give a prime
-- 4^n ± 4^k ± 1. Small primes are certified by trial division; larger ones by a
-- Lucas certificate (a primitive root and the factorization of p - 1, whose prime
-- factors are certified by trial division), all checked by the kernel.
-- Credit: @shayan621993

namespace A196

/-- Trial division from `d` upwards, with explicit fuel. -/
def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, d => if n < d * d then true else if n % d = 0 then false else noDivFrom n f (d+1)

theorem noDivFrom_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d + f) * (d + f) →
    (noDivFrom n f d = true ↔ ∀ e, d ≤ e → e * e ≤ n → ¬ e ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd hf
    simp only [noDivFrom, true_iff]
    intro e he hee
    exact absurd (lt_of_lt_of_le hf (Nat.mul_le_mul he he)) (not_lt.2 hee)
  | succ f ih =>
    intro d hd hf
    simp only [noDivFrom]
    split_ifs with h1 h2
    · simp only [true_iff]
      intro e he hee
      exact absurd (lt_of_lt_of_le h1 (Nat.mul_le_mul he he)) (not_lt.2 hee)
    · simp only [false_iff, not_forall, not_not]
      exact ⟨d, le_rfl, not_lt.1 h1, Nat.dvd_of_mod_eq_zero h2⟩
    · rw [ih (d+1) (by omega) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hf)]
      constructor
      · intro h e he hee
        rcases Nat.eq_or_lt_of_le he with rfl | hlt
        · exact fun hd' => h2 (Nat.mod_eq_zero_of_dvd hd')
        · exact h e hlt hee
      · intro h e he hee
        exact h e (by omega) hee

def primeB (n : ℕ) : Bool := 2 ≤ n && noDivFrom n n 2

theorem primeB_iff (n : ℕ) : primeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro hn
  rw [noDivFrom_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · intro h m hm hms
    exact h m hm (Nat.le_sqrt.1 hms)
  · intro h e he hee
    exact h e he (Nat.le_sqrt.2 hee)

/-- Modular powering by repeated squaring, with explicit fuel. -/
def pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f+1, e => if e = 0 then 1 % m else
      if e % 2 = 1 then (pm m a f (e / 2) * pm m a f (e / 2) % m) * a % m
      else pm m a f (e / 2) * pm m a f (e / 2) % m

theorem pm_spec (m a : ℕ) : ∀ f e, e < 2 ^ f → pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst he; simp [pm]
  | succ f ih =>
    intro e he
    simp only [pm]
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [ih _ h2]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ]
      congr 1; congr 1; omega
    · rw [← Nat.mul_mod, ← pow_add]
      congr 1; congr 1; omega

def pw (m a e : ℕ) : ℕ := pm m a 64 e

theorem pw_spec (m a e : ℕ) (he : e < 2 ^ 64) : pw m a e = a ^ e % m := pm_spec m a 64 e he

/-- Lucas certificate: `L` lists the prime powers of `p - 1`. -/
def certOK (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide (2 < p) && decide (p < 2 ^ 64) && pw p a (p - 1) == 1 &&
    (L.map (fun x => x.1 ^ x.2)).prod == p - 1 &&
    L.all (fun x => primeB x.1 && pw p a ((p - 1) / x.1) != 1)

theorem castPow_eq_one {p : ℕ} (hp : 1 < p) (a e : ℕ) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr (by omega)]

theorem certOK_sound (p a : ℕ) (L : List (ℕ × ℕ)) (h : certOK p a L = true) : p.Prime := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq, primeB_iff] at h
  obtain ⟨⟨⟨⟨h2, h64⟩, ha⟩, hprod⟩, hall⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [castPow_eq_one (by omega), ← pw_spec p a _ (by omega)]
    exact ha
  · intro q hq hqd
    rw [← hprod] at hqd
    obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxq := hall x hx
    have hq1 : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq hxq.1).mp (hq.dvd_of_dvd_pow hqy)
    subst hq1
    rw [ne_eq, castPow_eq_one (by omega), ← pw_spec p a _ (by
      have := Nat.div_le_self (p - 1) x.1; omega)]
    exact hxq.2

end A196

open A196 in
theorem OMA.solution : OMA.R_oeis_a196778_R1.H1 := by
  intro n h1 h30
  interval_cases n
  · exact ⟨0, by norm_num, -1, -1, by norm_num, by norm_num, 2,
      (primeB_iff 2).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 19,
      (primeB_iff 19).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 67,
      (primeB_iff 67).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, -1, -1, by norm_num, by norm_num, 251,
      (primeB_iff 251).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, -1, 1, by norm_num, by norm_num, 1021,
      (primeB_iff 1021).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 4099,
      (primeB_iff 4099).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, -1, 1, by norm_num, by norm_num, 16381,
      (primeB_iff 16381).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 65539,
      (primeB_iff 65539).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 262147,
      (primeB_iff 262147).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, -1, 1, by norm_num, by norm_num, 1048573,
      (primeB_iff 1048573).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, -1, 1, by norm_num, by norm_num, 4194301,
      (primeB_iff 4194301).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, -1, 1, by norm_num, by norm_num, 16777213,
      (primeB_iff 16777213).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, -1, -1, by norm_num, by norm_num, 67108859,
      (primeB_iff 67108859).mp (by decide +kernel), by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 268435459,
      (primeB_iff 268435459).mp (by decide +kernel), by norm_num⟩
  · exact ⟨9, by norm_num, -1, 1, by norm_num, by norm_num, 1073479681,
      certOK_sound 1073479681 11 [(2,18),(3,2),(5,1),(7,1),(13,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨15, by norm_num, -1, 1, by norm_num, by norm_num, 3221225473,
      certOK_sound 3221225473 5 [(2,30),(3,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨11, by norm_num, -1, 1, by norm_num, by norm_num, 17175674881,
      certOK_sound 17175674881 22 [(2,22),(3,2),(5,1),(7,1),(13,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨10, by norm_num, -1, 1, by norm_num, by norm_num, 68718428161,
      certOK_sound 68718428161 7 [(2,20),(3,1),(5,1),(17,1),(257,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨18, by norm_num, -1, 1, by norm_num, by norm_num, 206158430209,
      certOK_sound 206158430209 22 [(2,36),(3,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨16, by norm_num, -1, 1, by norm_num, by norm_num, 1095216660481,
      certOK_sound 1095216660481 13 [(2,32),(3,1),(5,1),(17,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨19, by norm_num, -1, 1, by norm_num, by norm_num, 4123168604161,
      certOK_sound 4123168604161 7 [(2,38),(3,1),(5,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨19, by norm_num, -1, 1, by norm_num, by norm_num, 17317308137473,
      certOK_sound 17317308137473 5 [(2,38),(3,2),(7,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨19, by norm_num, -1, 1, by norm_num, by norm_num, 70093866270721,
      certOK_sound 70093866270721 7 [(2,38),(3,1),(5,1),(17,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨22, by norm_num, -1, 1, by norm_num, by norm_num, 263882790666241,
      certOK_sound 263882790666241 7 [(2,44),(3,1),(5,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨22, by norm_num, -1, 1, by norm_num, by norm_num, 1108307720798209,
      certOK_sound 1108307720798209 11 [(2,44),(3,2),(7,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨24, by norm_num, -1, 1, by norm_num, by norm_num, 4222124650659841,
      certOK_sound 4222124650659841 19 [(2,48),(3,1),(5,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨15, by norm_num, -1, 1, by norm_num, by norm_num, 18014397435740161,
      certOK_sound 18014397435740161 19 [(2,30),(3,2),(5,1),(7,1),(13,1),(17,1),(241,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨10, by norm_num, -1, 1, by norm_num, by norm_num, 72057594036879361,
      certOK_sound 72057594036879361 29 [(2,20),(3,3),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨17, by norm_num, -1, 1, by norm_num, by norm_num, 288230358971842561,
      certOK_sound 288230358971842561 11 [(2,34),(3,2),(5,1),(7,1),(13,1),(17,1),(241,1)] (by decide +kernel), by norm_num⟩
  · exact ⟨9, by norm_num, -1, 1, by norm_num, by norm_num, 1152921504606584833,
      certOK_sound 1152921504606584833 10 [(2,18),(3,2),(7,2),(43,1),(127,1),(337,1),(5419,1)] (by decide +kernel), by norm_num⟩
