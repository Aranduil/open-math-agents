import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Reduction of the least-prime-29 subcase `H1`.

The exponent of `29` in `m^2` is even At least four (from `841 ∣ m`).  The
Lucas/Euler forbidden-prime certificate excludes exponents `2, 6, 8, 10, 12, 14`
for `29`; since `26 σ(m^2) + 1 = 27 m^2`, only exponent `4` (i.e. `29^2 || m`)
or exponent at least `16` (i.e. `29^8 ∣ m`) survive.  The reduction splits the
parent step exactly into these two branches.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction Finset

section
open Classical

private def binaryPow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let y := binaryPow a p k (n/2)
    (y*y*(if n%2 = 0 then 1 else a))%p

private theorem binaryPow_val {a p k n : ℕ} (lt : n < 2^k) :
    ((binaryPow a p k n : ℕ) : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero => simp at lt; simp [binaryPow, lt]
  | succ k ih =>
    rw [pow_succ] at lt
    rw [binaryPow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih (by omega), ← pow_add]
    split
    · rw [Nat.cast_one, mul_one]
      congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega

private theorem binaryPow_test {a p k n : ℕ} (lt : n < 2^k) :
    (a : ZMod p)^n = 1 ↔ binaryPow a p k n % p = 1 % p := by
  rw [← binaryPow_val lt, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  rfl

private theorem primeMember {q : ℕ} {s : List {n : ℕ // n.Prime}}
    (hq : q.Prime) (dvd : q ∣ (s.map Subtype.val).prod) : q ∈ s.map Subtype.val := by
  induction s with
  | nil => exact (hq.not_dvd_one (by simpa using dvd)).elim
  | cons p s ih =>
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at dvd
    rcases dvd with h | h
    · exact List.mem_cons.mpr (.inl (((Nat.dvd_prime p.2).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih h))

private theorem certify {p : ℕ} (a k : ℕ) (s : List {n : ℕ // n.Prime})
    (ok : (decide (p-1 < 2^k ∧ (s.map Subtype.val).prod = p-1 ∧ binaryPow a p k (p-1) % p = 1 % p)
      && (s.map Subtype.val).all (fun q => binaryPow a p k ((p-1)/q) % p != 1 % p)) = true) :
    Nat.Prime p := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at ok
  obtain ⟨⟨lt, prod, pow⟩, all⟩ := ok
  refine lucas_primality p (a : ZMod p) ((binaryPow_test lt).mpr pow) ?_
  intro q hq dvd
  rw [ne_eq, binaryPow_test ((Nat.div_le_self (p-1) q).trans_lt lt)]
  exact all q (primeMember hq (by rw [prod]; exact dvd))

private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr3 : Nat.Prime 3 := by norm_num
private theorem pr7 : Nat.Prime 7 := by norm_num
private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr17 : Nat.Prime 17 := by norm_num
private theorem pr29 : Nat.Prime 29 := by norm_num
private theorem pr67 : Nat.Prime 67 := by norm_num
private theorem pr109 : Nat.Prime 109 := by norm_num
private theorem pr149 : Nat.Prime 149 := by norm_num
private theorem pr179 : Nat.Prime 179 := by norm_num
private theorem pr521 : Nat.Prime 521 := by norm_num

private theorem pr66947 : Nat.Prime 66947 :=
  certify 2 17 [⟨2,pr2⟩,⟨11,pr11⟩,⟨17,pr17⟩,⟨179,pr179⟩] (by decide +kernel)

private theorem pr1205047 : Nat.Prime 1205047 :=
  certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨66947,pr66947⟩] (by decide +kernel)

private theorem pr18944890940537 : Nat.Prime 18944890940537 :=
  certify 3 45 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨11,pr11⟩,⟨11,pr11⟩,⟨109,pr109⟩,⟨149,pr149⟩,⟨1205047,pr1205047⟩] (by decide +kernel)

private def Forbidden (q : ℕ) : Prop :=
  q = 3 ∨ (q.Prime ∧ 3 < q ∧ (3 : ZMod q) ^ ((q-1)/2) ≠ 1)

private theorem forbid {q : ℕ} (k : ℕ) (hp : q.Prime)
    (ok : 3 < q ∧ (q-1)/2 < 2^k ∧ binaryPow 3 q k ((q-1)/2) % q ≠ 1 % q) : Forbidden q := by
  refine Or.inr ⟨hp, ok.1, ?_⟩
  rw [ne_eq, ← Nat.cast_ofNat (R := ZMod q) (n := 3), binaryPow_test ok.2.1]
  exact ok.2.2

private theorem forb7 : Forbidden 7 := forbid 3 pr7 (by decide +kernel)
private theorem forb67 : Forbidden 67 := forbid 7 pr67 (by decide +kernel)
private theorem forb521 : Forbidden 521 := forbid 10 pr521 (by decide +kernel)
private theorem forbBig : Forbidden 18944890940537 := forbid 45 pr18944890940537 (by decide +kernel)

private def banned : List {q : ℕ // Forbidden q} :=
  [⟨7, forb7⟩, ⟨67, forb67⟩, ⟨521, forb521⟩, ⟨18944890940537, forbBig⟩]

private def geom (p e : ℕ) : ℕ :=
  if 1 < p then (p^(e+1)-1)/(p-1) else ∑ i ∈ range (e+1), p^i

private theorem geom_eq (p e : ℕ) : geom p e = ∑ i ∈ range (e+1), p^i := by
  unfold geom
  split
  next h =>
    rw [← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (show 0 < p-1 by omega)]
  next => rfl

private theorem sigma_geom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa [geom_eq, sigma_one_apply] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)

private theorem geom_dvd_sigma {m : ℕ} (hm0 : m ≠ 0) (hm29 : 29 ∣ m) :
    geom 29 (2 * m.factorization 29) ∣ sigma 1 (m ^ 2) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hfac : (m ^ 2).factorization 29 = 2 * m.factorization 29 := by
    simp [Nat.factorization_pow]
  have hmem : 29 ∈ (m ^ 2).primeFactors := by
    rw [Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0)]
    exact Nat.mem_primeFactors.mpr ⟨pr29, hm29, hm0⟩
  have hdvd : geom 29 ((m ^ 2).factorization 29) ∣
      ∏ p ∈ (m ^ 2).primeFactors, geom p ((m ^ 2).factorization p) :=
    Finset.dvd_prod_of_mem (fun p => geom p ((m ^ 2).factorization p)) hmem
  rw [hfac] at hdvd
  rwa [sigma_one_apply, sigma_geom hm2]

private theorem banned_contra {m k : ℕ} (hm0 : m ≠ 0) (hm29 : 29 ∣ m)
    (hk : m.factorization 29 = k)
    (avoidF : ∀ q, Forbidden q → ¬ q ∣ sigma 1 (m ^ 2))
    (hchk : banned.any (fun q => geom 29 (2 * k) % q.val == 0) = true) : False := by
  obtain ⟨q, hqmem, hqmod⟩ := List.any_eq_true.mp hchk
  have hqdiv : q.val ∣ geom 29 (2 * k) :=
    Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hqmod)
  have hg : geom 29 (2 * m.factorization 29) ∣ sigma 1 (m ^ 2) :=
    geom_dvd_sigma hm0 hm29
  rw [hk] at hg
  exact avoidF q.val q.property (dvd_trans hqdiv hg)

def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1493) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    (29 ^ 2 ∣ m ∧ ¬ 29 ^ 3 ∣ m) → False

def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1493) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    29 ^ 8 ∣ m → False

theorem main : H1 → H2 →
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hodd hcard h29 h841 hmin hex h3 h7e hEuler h3s h5s h7s h17s h19s h29s h31s h41s h43s h53s h67s h13 h4 h26
  have hm0 : m ≠ 0 := by
    have := Nat.odd_iff.mp hodd
    omega
  have avoidF : ∀ q, Forbidden q → ¬ q ∣ sigma 1 (m ^ 2) := by
    intro q hq
    rcases hq with rfl | ⟨hqp, hq3, hqbad⟩
    · exact h3s
    · exact hEuler q hqp hq3 hqbad
  have hk2 : 2 ≤ m.factorization 29 := by
    have hsq : 29 ^ 2 ∣ m := by
      simpa [show (29 : ℕ) ^ 2 = 841 by norm_num] using h841
    exact (pr29.pow_dvd_iff_le_factorization hm0).mp hsq
  have hbranch : (29 ^ 2 ∣ m ∧ ¬ 29 ^ 3 ∣ m) ∨ 29 ^ 8 ∣ m := by
    by_cases h8 : 8 ≤ m.factorization 29
    · exact Or.inr ((pr29.pow_dvd_iff_le_factorization hm0).mpr h8)
    · have hklt : m.factorization 29 < 8 := by omega
      have hcases : m.factorization 29 = 2 ∨ m.factorization 29 = 3 ∨
          m.factorization 29 = 4 ∨ m.factorization 29 = 5 ∨
          m.factorization 29 = 6 ∨ m.factorization 29 = 7 := by omega
      rcases hcases with hk | hk | hk | hk | hk | hk
      · refine Or.inl ⟨(pr29.pow_dvd_iff_le_factorization hm0).mpr (by omega), ?_⟩
        intro h3d
        have h3le : 3 ≤ m.factorization 29 := (pr29.pow_dvd_iff_le_factorization hm0).mp h3d
        omega
      · exfalso
        exact banned_contra (k := 3) hm0 h29 hk avoidF (by decide +kernel)
      · exfalso
        exact banned_contra (k := 4) hm0 h29 hk avoidF (by decide +kernel)
      · exfalso
        exact banned_contra (k := 5) hm0 h29 hk avoidF (by decide +kernel)
      · exfalso
        exact banned_contra (k := 6) hm0 h29 hk avoidF (by decide +kernel)
      · exfalso
        exact banned_contra (k := 7) hm0 h29 hk avoidF (by decide +kernel)
  rcases hbranch with hleft | hright
  · exact h1 m hodd hcard h29 h841 hmin hex h3 h7e hEuler h3s h5s h7s h17s h19s h29s h31s h41s h43s h53s h67s h13 h4 h26 hleft
  · exact h2 m hodd hcard h29 h841 hmin hex h3 h7e hEuler h3s h5s h7s h17s h19s h29s h31s h41s h43s h53s h67s h13 h4 h26 hright

end
end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
