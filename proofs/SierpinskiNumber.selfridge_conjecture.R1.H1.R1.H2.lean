import OMAReductions.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1
import Mathlib

/-!
Proth certificates for the 71 coefficients k of the middle tier: for each k an exponent
n <= 16384 is given (found by a sieved search with PARI/GP; minimality is neither needed nor
proved; all exponents lie in 2070 .. 16249), and k * 2 ^ n + 1 is proved prime by
Proth's theorem: a ^ ((N - 1) / 2) = -1 (mod N) for N = k * 2 ^ n + 1 with k < 2 ^ n.
The certificate lemma follows the merged file
proofs/SierpinskiNumber.prime_sierpinski_problem.R1.H1.R1.H2.R1.H2.lean; the squaring chain
forces each intermediate residue to a numeral (match on its value), so the kernel checks each
chain in one piece without stored intermediate residues.
-/

namespace ProthTier2
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 100000 in
section

/-- `squareChain m t x = x ^ (2 ^ t) % m`, evaluated strictly. -/
def squareChain (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x =>
    match x * x % m with
    | 0 => squareChain m t 0
    | y + 1 => squareChain m t (y + 1)

/-- Binary modular exponentiation. -/
def modularPower (m a : ℕ) : ℕ → ℕ :=
  Nat.binaryRec 1 (fun b _ x => (x * x * (if b then a else 1)) % m)

theorem squareChain_succ (m t x : ℕ) :
    squareChain m (t + 1) x = squareChain m t (x * x % m) := by
  show (match x * x % m with
    | 0 => squareChain m t 0
    | y + 1 => squareChain m t (y + 1)) = squareChain m t (x * x % m)
  generalize x * x % m = z
  cases z <;> rfl

theorem cast_mod {d m : ℕ} (hd : d ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod d) = x := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hd]

theorem cast_modularPower {d m : ℕ} (hd : d ∣ m) (a k : ℕ) :
    ((modularPower m a k : ℕ) : ZMod d) = (a : ZMod d) ^ k := by
  induction k using Nat.binaryRec with
  | zero => simp [modularPower]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h
      simp [modularPower]
    · rw [modularPower, Nat.binaryRec_eq b n (Or.inr (by
        intro hn
        cases b <;> simp_all)), cast_mod hd]
      push_cast
      unfold modularPower at ih
      rw [ih]
      cases b <;> simp [Nat.bit, two_mul, pow_add, mul_assoc]

theorem cast_squareChain {d m : ℕ} (hd : d ∣ m) (t x : ℕ) :
    ((squareChain m t x : ℕ) : ZMod d) = (x : ZMod d) ^ (2 ^ t) := by
  induction t generalizing x with
  | zero => simp [squareChain]
  | succ t ih =>
    rw [squareChain_succ, ih, cast_mod hd, Nat.cast_mul, ← pow_two, ← pow_mul,
      pow_succ']

/-- Proth's theorem in certificate form. -/
theorem prime_of_certificate (k n a : ℕ) (hk : 0 < k) (hn : 0 < n) (hsize : k < 2 ^ n)
    (hc : squareChain (k * 2 ^ n + 1) (n - 1) (modularPower (k * 2 ^ n + 1) a k) + 1 =
      k * 2 ^ n + 1) :
    (k * 2 ^ n + 1).Prime := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hc
  set m := k * 2 ^ (t + 1) + 1 with hmdef
  have hm : 0 < m := by omega
  have hm' : 1 < m := by
    have hpos : 0 < k * 2 ^ (t + 1) := by positivity
    omega
  by_contra hn'
  let d := m.minFac
  have hd : d.Prime := Nat.minFac_prime hm'.ne'
  have hdm : d ∣ m := Nat.minFac_dvd m
  have hmOdd : m % 2 = 1 := by
    rw [hmdef, pow_succ, ← Nat.mul_assoc]
    omega
  have hd2 : 2 < d := by
    refine lt_of_le_of_ne hd.two_le ?_
    intro h
    have h2m : 2 ∣ m := h ▸ hdm
    omega
  have : Fact d.Prime := ⟨hd⟩
  have : Fact (2 < d) := ⟨hd2⟩
  let x : ZMod d := (a : ZMod d) ^ k
  have hneg : x ^ (2 ^ t) = -1 := by
    have h := congrArg (fun j : ℕ => (j : ZMod d)) hc
    simp only [Nat.cast_add, Nat.cast_one] at h
    rw [cast_squareChain hdm, cast_modularPower hdm,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hx : x ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hx0 : x ≠ 0 := by
    rintro h
    simp [h] at hx
  have ho : orderOf x = 2 ^ (t + 1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hx
    intro p hp hpd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd)
    subst p
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), hneg]
    exact ZMod.neg_one_ne_one
  have hle : 2 ^ (t + 1) ≤ d - 1 :=
    Nat.le_of_dvd (by omega) (ho ▸ ZMod.orderOf_dvd_card_sub_one hx0)
  have hs := Nat.minFac_sq_le_self hm hn'
  change d ^ 2 ≤ m at hs
  have hstrict : m < d ^ 2 := by
    have hb : (2 ^ (t + 1) : ℕ) + 1 ≤ d := by omega
    have hsquare := Nat.mul_le_mul hb hb
    have hkbound : k * 2 ^ (t + 1) ≤ 2 ^ (t + 1) * 2 ^ (t + 1) :=
      Nat.mul_le_mul_right _ hsize.le
    rw [hmdef]
    nlinarith
  omega

def L : List (ℕ × ℕ) := [(383, 6393), (2897, 9715), (3443, 3137), (4861, 2492), (6319, 4606), (7493, 5249), (7909, 2174), (7957, 5064), (8543, 5793), (9323, 3013), (10583, 2689), (10967, 2719), (12527, 2435), (16519, 3434), (16987, 2748), (17597, 3799), (17701, 2700), (18203, 6141), (19021, 2608), (20851, 10672), (21167, 6095), (23779, 5234), (24151, 2508), (25171, 2456), (25339, 4438), (25861, 4848), (30091, 2184), (31951, 3084), (32393, 4365), (34565, 3361), (34711, 10464), (35987, 2795), (36781, 4824), (38029, 2778), (40547, 12983), (42257, 2667), (43429, 4290), (45737, 2375), (46159, 4790), (46403, 3057), (47179, 2918), (47911, 5568), (49219, 16102), (51617, 2675), (52771, 9900), (52909, 3518), (54739, 14282), (56543, 2501), (57503, 5697), (60829, 6398), (62761, 15064), (63379, 2070), (64039, 2246), (65057, 8899), (65477, 5887), (65791, 2760), (67193, 16249), (67759, 10402), (67913, 5773), (70261, 3048), (71869, 5130), (72197, 2171), (73189, 4278), (73253, 6889), (74221, 4188), (74959, 4274), (76261, 2156), (76969, 3702), (77267, 4159), (77341, 5076), (77521, 3336)]

theorem key : ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ 16384 ∧ p.1 < 2 ^ p.2 ∧
    squareChain (p.1 * 2 ^ p.2 + 1) (p.2 - 1) (modularPower (p.1 * 2 ^ p.2 + 1) 3 p.1) + 1 =
      p.1 * 2 ^ p.2 + 1 := by
  decide +kernel

end
end

end ProthTier2

open ProthTier2

theorem OMA.solution : OMA.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1.H2 := by
  intro k hk
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ ProthTier2.L, p.1 = k := by revert k; decide +kernel
  obtain ⟨a, b, c, d, e⟩ := ProthTier2.key p hp
  exact ⟨p.2, c, ProthTier2.prime_of_certificate _ _ 3 a b d e⟩
