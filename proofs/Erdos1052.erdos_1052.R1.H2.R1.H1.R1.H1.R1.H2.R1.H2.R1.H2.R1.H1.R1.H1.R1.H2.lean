import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
open List (mem_nil_iff)
open Finset

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: 3 is the only repeated odd prime of the unitary perfect number n, its exponent is 13,
-- and a = padicValNat 2 n is an odd multiple of 424 (a mod 848 = 424).  This case is impossible, so any bound works.

namespace S1E1052L424

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main

-- Section 1. Lucas certificates for the 122-digit prime factor of 2^424 + 1.
-- 2^424 + 1 = 257 * 1697 * P122.  The certificate pattern is the one of the theorems prime_<p> in
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean (lucas_primality and reduce_mod_char);
-- the prime factorizations of p - 1 were computed for this file.

theorem cast_ne_one_424 {p r : ℕ} (h1 : 1 < r) (h2 : r < p) : ((r : ℕ) : ZMod p) ≠ 1 := by
  intro h
  have h' : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h]; simp
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (lt_trans h1 h2)] at h'
  omega

theorem zne (N g e v : ℕ) (h1 : 1 < v) (h2 : v < N)
    (hg : (g : ZMod N) ^ e = ((v : ℕ) : ZMod N)) : (g : ZMod N) ^ e ≠ 1 := by
  rw [hg]
  exact cast_ne_one_424 h1 h2

/-- Modular exponentiation in base-256 chunks with fuel. -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => powMod v f b (e / 256) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v b f e : ℕ) (h : e < 256 ^ f) : powMod v f b e = b ^ e % v := by
  induction f generalizing e with
  | zero =>
    rw [pow_zero] at h
    obtain rfl : e = 0 := by omega
    simp [powMod]
  | succ f ih =>
    rw [pow_succ] at h
    rw [powMod, ih _ (by omega), ← Nat.mod_mul_mod, ← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add,
      Nat.div_add_mod']

theorem castPow (p a e : ℕ) (hp : 1 < p) (he : e < 256 ^ 52) :
    (a : ZMod p) ^ e = 1 ↔ powMod p 52 a e = 1 := by
  rw [powMod_eq p a 52 e he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  change a ^ e % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

/-- A Lucas certificate checked by the kernel; `l` lists the prime powers of `p - 1`. -/
theorem lucasN (p a : ℕ) (l : List (ℕ × ℕ)) (hfac : ∀ q ∈ l, q.1.Prime := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (hp : 1 < p := by norm_num) (hb : p < 256 ^ 52 := by norm_num)
    (hprod : p - 1 = (l.map fun q => q.1 ^ q.2).prod := by decide +kernel)
    (hmain : powMod p 52 a (p - 1) = 1 := by decide +kernel)
    (hsub : l.all (fun q => powMod p 52 a ((p - 1) / q.1) != 1) = true := by decide +kernel) :
    p.Prime := by
  refine lucas_primality p a ((castPow p a _ hp (by omega)).2 hmain) fun q hq hd => ?_
  rw [hprod] at hd
  obtain ⟨_, hy, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hfac x hx)).1 (hq.dvd_of_dvd_pow hqx)
  have := Nat.div_le_self (p - 1) x.1
  rw [ne_eq, castPow p a _ hp (by omega)]
  simpa using (List.all_eq_true.1 hsub) x hx

theorem pr424_212312431 : Nat.Prime 212312431 :=
  lucasN 212312431 3 [(2, 1), (3, 2), (5, 1), (11, 1), (214457, 1)]

theorem pr424_7070469846317 : Nat.Prime 7070469846317 :=
  lucasN 7070469846317 2 [(2, 2), (85819, 1), (20597041, 1)]

theorem pr424_601209015715120237651 : Nat.Prime 601209015715120237651 :=
  lucasN 601209015715120237651 3 [(2, 1), (3, 2), (5, 2), (127, 1), (659, 1), (647617, 1), (24649357, 1)]

theorem pr424_4664179543917902803696459 : Nat.Prime 4664179543917902803696459 :=
  lucasN 4664179543917902803696459 3 [(2, 1), (3, 2), (431, 1), (601209015715120237651, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr424_601209015715120237651 | norm_num

theorem pr424_59593691 : Nat.Prime 59593691 :=
  lucasN 59593691 2 [(2, 1), (5, 1), (13, 1), (19, 1), (23, 1), (1049, 1)]

theorem pr424_4382485688481880477 : Nat.Prime 4382485688481880477 :=
  lucasN 4382485688481880477 5 [(2, 2), (3, 1), (7, 3), (47, 1), (97, 1), (3919, 1), (59593691, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr424_59593691 | norm_num

theorem pr424_6542463879821190980177083 : Nat.Prime 6542463879821190980177083 :=
  lucasN 6542463879821190980177083 2 [(2, 1), (3, 2), (197, 1), (421, 1), (4382485688481880477, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr424_4382485688481880477 | norm_num

theorem pr424_143934205356066201563895827 : Nat.Prime 143934205356066201563895827 :=
  lucasN 143934205356066201563895827 2 [(2, 1), (11, 1), (6542463879821190980177083, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr424_6542463879821190980177083 | norm_num

theorem pr424_205719441953 : Nat.Prime 205719441953 :=
  lucasN 205719441953 3 [(2, 5), (2711, 1), (2371351, 1)]

theorem pr424_195748758767437 : Nat.Prime 195748758767437 :=
  lucasN 195748758767437 5 [(2, 2), (3, 1), (7, 1), (77069, 1), (30237091, 1)]

theorem pr424_248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 :=
  lucasN 248411481702484405280107514962673 3 [(2, 4), (31, 1), (12437, 1), (205719441953, 1), (195748758767437, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr424_205719441953 | exact pr424_195748758767437 | norm_num

theorem pr424_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 :=
  lucasN 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 [(2, 3), (7, 1), (5527, 1), (7070469846317, 1), (4664179543917902803696459, 1), (143934205356066201563895827, 1), (248411481702484405280107514962673, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr424_7070469846317 | exact pr424_4664179543917902803696459 | exact pr424_143934205356066201563895827 | exact pr424_248411481702484405280107514962673 | norm_num

theorem pr424_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 :=
  lucasN 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 [(2, 5), (53, 1), (281, 1), (2690041, 1), (212312431, 1), (364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr424_212312431 | exact pr424_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 | norm_num

-- Section 2. The class a = 424 mod 848 is impossible.
-- If a is an odd multiple of 424 then 2^424 + 1 divides 2^a + 1, so its prime factor P122 is a simple prime
-- of n; 1129 divides P122 + 1, so 1129 is a simple prime of n; and 5 divides both 1129 + 1 and 19 + 1, where
-- 19 is forced by 3^13 + 1 = 4 * 398581 and 398581 + 1 = 2 * 17 * 19 * 617.  The prime 5 has two sources.
theorem not_odd_mul_424 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    m % (2 * 424) ≠ 424 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (mem_singleton.1 h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro h
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 424) h
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have e424 : (2 : ℕ) ^ 424 = 2 ^ 212 * 2 ^ 212 := by rw [← pow_add]
  rw [e424] at hd
  have qbig : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∣ 2 ^ 212 * 2 ^ 212 + 1 := ⟨436129, by norm_num⟩
  have gbig : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∈ P := S2 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 pr424_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by norm_num) (hnz (by norm_num)) (qbig.trans hd)
  have g1129 : 1129 ∈ P := S1 1129 (by norm_num) (by norm_num) (hnz (by norm_num)) 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 gbig (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1129 g1129 (by norm_num) (by norm_num)) (by norm_num)

-- Section 3. From a unitary perfect number to the balance equation (as in the main theorems of the parent files).
theorem no_upn_424 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13)
    (hc : padicValNat 2 n % 848 = 424) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).1 ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).2 he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have t1 := not_odd_mul_424 hP E
  rw [ha] at t1
  exact t1 hc

end S1E1052L424

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ _ hc => ?_⟩
  exact (S1E1052L424.no_upn_424 h hiff he hc).elim
