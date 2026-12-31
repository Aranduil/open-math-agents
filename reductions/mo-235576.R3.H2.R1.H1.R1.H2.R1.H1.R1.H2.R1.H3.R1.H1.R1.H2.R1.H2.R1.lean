import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)
-- Credit: @Qwert-ly

/-!
Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2`
to the `71 ∣ m` subcase (`H1`) and the forced `73 ^ 5 ∣ m` subcase (`H2`).

The exponent obstructions for `73` in `m ^ 2` use the forbidden factors
`3`, `28792661`, and `153436090543`; the latter two are certified with
Lucas primality and binary-power non-residuosity tests.
-/

section
open Classical

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

open Finset ArithmeticFunction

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
private theorem pr5 : Nat.Prime 5 := by norm_num
private theorem pr7 : Nat.Prime 7 := by norm_num
private theorem pr13 : Nat.Prime 13 := by norm_num
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr41 : Nat.Prime 41 := by norm_num
private theorem pr73 : Nat.Prime 73 := by norm_num
private theorem pr751 : Nat.Prime 751 := by norm_num
private theorem pr1801 : Nat.Prime 1801 := by norm_num

private theorem pr28792661 : Nat.Prime 28792661 :=
  certify 2 25 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨37,pr37⟩,⟨41,pr41⟩,⟨73,pr73⟩] (by decide +kernel)

private theorem pr153436090543 : Nat.Prime 153436090543 :=
  certify 3 38 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨37,pr37⟩,⟨73,pr73⟩,⟨751,pr751⟩,⟨1801,pr1801⟩] (by decide +kernel)

private theorem nonResidue_of_test {q : ℕ} (k : ℕ)
    (ok : 3 < q ∧ (q - 1) / 2 < 2 ^ k ∧ binaryPow 3 q k ((q - 1) / 2) % q ≠ 1 % q) :
    3 < q ∧ (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 := by
  refine ⟨ok.1, ?_⟩
  rw [ne_eq, ← Nat.cast_ofNat (R := ZMod q) (n := 3), binaryPow_test ok.2.1]
  exact ok.2.2

private theorem nonResidue287 :
    3 < 28792661 ∧ (3 : ZMod 28792661) ^ ((28792661 - 1) / 2) ≠ 1 :=
  nonResidue_of_test 25 (by decide +kernel)

private theorem nonResidue153 :
    3 < 153436090543 ∧ (3 : ZMod 153436090543) ^ ((153436090543 - 1) / 2) ≠ 1 :=
  nonResidue_of_test 38 (by decide +kernel)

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

/-- Subcase `71 ∣ m` in `ω(m) = 6`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 71 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 73) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    71 ∣ m → False

/-- Subcase `73 ^ 5 ∣ m` in `ω(m) = 6`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 71 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 73) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    (∀ p : ℕ, p.Prime → p ∣ m → 73 ≤ p) → 73 ^ 5 ∣ m → False

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hodd hc6 hge71 hle73 hm3 hm7 h841 h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 hdiv4 heq
  have hle73' := hle73
  have hnot71 : 71 ∣ m → False := h1 m hodd hc6 hge71 hle73' hm3 hm7 h841 h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 hdiv4 heq
  obtain ⟨p, hp, hpd, hp73⟩ := hle73
  have hp71 := hge71 p hp hpd
  have hpc : p = 71 ∨ p = 73 := by
    have hle : p ≤ 73 := hp73
    have hge : 71 ≤ p := hp71
    interval_cases p
    · left; rfl
    · exfalso; revert hp; decide
    · right; rfl
  rcases hpc with rfl | rfl
  · exact hnot71 hpd
  · have lb73 : ∀ q : ℕ, q.Prime → q ∣ m → 73 ≤ q := by
      intro q hq hqd
      have hq71 := hge71 q hq hqd
      by_contra! hlt
      have hqle : q ≤ 72 := by omega
      interval_cases q
      · exact hnot71 hqd
      · revert hq; decide
    have m0 : m ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
    have hfac_pos : 1 ≤ m.factorization 73 := by
      have := pr73.factorization_pos_of_dvd m0 hpd
      omega
    have hnotle : ¬ m.factorization 73 ≤ 4 := by
      intro hle
      let n := m ^ 2
      have pos : n ≠ 0 := pow_ne_zero _ m0
      have pf : n.primeFactors = m.primeFactors := Nat.primeFactors_pow _ (by decide)
      have mem73 : 73 ∈ n.primeFactors := by
        rw [pf]
        exact Nat.mem_primeFactors.mpr ⟨pr73, hpd, m0⟩
      have gdvd : geom 73 (n.factorization 73) ∣ sigma 1 n := by
        rw [sigma_one_apply, sigma_geom pos]
        exact Finset.dvd_prod_of_mem (fun j => geom j (n.factorization j)) mem73
      have hfac : n.factorization 73 = 2 * m.factorization 73 := by
        simp [n, Nat.factorization_pow]
      have h287 : ¬ 28792661 ∣ sigma 1 n :=
        hs_e 28792661 pr28792661 nonResidue287.1 nonResidue287.2
      have h153 : ¬ 153436090543 ∣ sigma 1 n :=
        hs_e 153436090543 pr153436090543 nonResidue153.1 nonResidue153.2
      have h3 : ¬ 3 ∣ sigma 1 n := hs3
      have hcases : m.factorization 73 = 1 ∨ m.factorization 73 = 2 ∨
          m.factorization 73 = 3 ∨ m.factorization 73 = 4 := by omega
      rcases hcases with ha | ha | ha | ha
      · have he : n.factorization 73 = 2 := by omega
        have hg : 3 ∣ geom 73 (n.factorization 73) := by
          rw [he]
          norm_num [geom]
        exact h3 (dvd_trans hg gdvd)
      · have he : n.factorization 73 = 4 := by omega
        have hg : 28792661 ∣ geom 73 (n.factorization 73) := by
          rw [he]
          norm_num [geom]
        exact h287 (dvd_trans hg gdvd)
      · have he : n.factorization 73 = 6 := by omega
        have hg : 153436090543 ∣ geom 73 (n.factorization 73) := by
          rw [he]
          norm_num [geom]
        exact h153 (dvd_trans hg gdvd)
      · have he : n.factorization 73 = 8 := by omega
        have hg : 3 ∣ geom 73 (n.factorization 73) := by
          rw [he]
          norm_num [geom]
        exact h3 (dvd_trans hg gdvd)
    have h73pow : 73 ^ 5 ∣ m :=
      (pr73.pow_dvd_iff_le_factorization m0).mpr (by omega)
    exact h2 m hodd hc6 hge71 hle73' hm3 hm7 h841 h6889 hs_e
      hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 hdiv4 heq lb73 h73pow

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

end
