import OMAReductions.R_oeis_a364131_R2
import Mathlib

/-!
# Higher odd powers of two in A364131

Put m = a+1. Every prime divisor of m up to 97 forces a path into the
cycle 29, 61, 89, 8009, 6659, 29 if a short list of local rows contains
its quadratic factor. Three rows in that cycle contain 13. Its only source
is the successor of 11, so at least two copies of 11 in the odd root would
be necessary. This uses no restriction on primes outside the given list.

The parent reduction is oeis-a364131.R2 by @Air-crypto. The forced 7-chain in
@yuka30240's oeis-a350072.R1 inspired the different collision at 13 used
here. Primality and successor gaps are checked by the kernel.
-/

namespace OMA.R_oeis_a364131_R2_H2_R1
open Finset ArithmeticFunction

-- Adapted from reductions/mo-379789.R1.H1.R2.lean, lines 68-118.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34ef76d088f0a8f4c3304342cd3b90f25744bc3c/proofs/Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R2.H3.R3.H4.R1.H1.lean#L33-L41 (via LTS Wiki)
private theorem mem_of_dvd_product {p : ℕ} (hp : p.Prime) (fs : List ℕ)
    (prime : ∀ q∈fs,q.Prime) (dvd : p∣fs.prod) : p∈fs := by
  induction fs with
  | nil => simp [hp.not_dvd_one] at dvd
  | cons q qs ih =>
    rw [List.prod_cons] at dvd
    rcases hp.dvd_mul.mp dvd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (prime q (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => prime r (by simp [hr])) h))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34ef76d088f0a8f4c3304342cd3b90f25744bc3c/reductions/oeis-a144743.R1.H2.R1.lean#L42-L80 (via LTS Wiki)
private theorem pratt (p a fuel : ℕ) (ps : List ℕ) (hp : ∀ q ∈ ps, q.Prime)
    (hprod : p-1 = ps.prod) (hsize : p-1 < 2^fuel) :
    let powMod : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun _ prev e =>
      if e = 0 then 1 else
        let t := prev (e/2)
        (t*t * (if e%2 = 0 then 1 else a)) % p)
    (Nat.cast (powMod fuel (p-1)) : ZMod p) = 1 →
    ps.all (fun q => decide ((Nat.cast (powMod fuel ((p-1)/q)) : ZMod p) ≠ 1)) = true →
    p.Prime := by
  intro powMod hpow hsmall
  have cast_powMod (k e : ℕ) (h : e < 2^k) : (Nat.cast (powMod k e) : ZMod p) = (a : ZMod p)^e := by
    induction k generalizing e with
    | zero =>
      have : e = 0 := by simpa using h
      subst e
      simp [powMod]
    | succ k ih =>
      by_cases he : e = 0
      · subst e
        simp [powMod]
      have h' : e/2 < 2^k := by rw [pow_succ] at h; omega
      have hh := ih (e/2) h'
      have hdecomp := Nat.mod_add_div e 2
      change (((if e = 0 then 1 else
        (powMod k (e/2) * powMod k (e/2) * (if e%2 = 0 then 1 else a)) % p : ℕ) : ZMod p)) = _
      rw [if_neg he, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hh, ← pow_add]
      by_cases hbit : e%2 = 0
      · simp only [if_pos hbit, Nat.cast_one, mul_one]
        congr 1
        omega
      · simp only [if_neg hbit, ← pow_succ]
        congr 1
        omega
  rw [cast_powMod _ _ hsize] at hpow
  apply lucas_primality p a hpow
  intro q hq hd
  rw [hprod] at hd
  have hqsmall := of_decide_eq_true (List.all_eq_true.mp hsmall q (mem_of_dvd_product hq ps hp hd))
  rwa [cast_powMod _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hsize)] at hqsmall


private lemma all_cons_prime {r : ℕ} {ps : List ℕ} (pr : r.Prime)
    (tail : ∀ q ∈ ps, q.Prime) : ∀ q ∈ r::ps, q.Prime := by
  intro q h
  rcases List.mem_cons.mp h with rfl|h
  · exact pr
  exact tail q h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr30097 : Nat.Prime 30097 := by
  apply pratt 30097 10 15 [2,2,2,2,3,3,11,19]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr30103 : Nat.Prime 30103 := by
  apply pratt 30103 3 15 [2,3,29,173]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr111409 : Nat.Prime 111409 := by
  apply pratt 111409 31 17 [2,2,2,2,3,11,211]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr111427 : Nat.Prime 111427 := by
  apply pratt 111427 3 17 [2,3,7,7,379]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr131063 : Nat.Prime 131063 := by
  apply pratt 131063 5 17 [2,19,3449]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr131071 : Nat.Prime 131071 := by
  apply pratt 131071 3 17 [2,3,5,17,257]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr174761 : Nat.Prime 174761 := by
  apply pratt 174761 3 18 [2,2,2,5,17,257]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr174763 : Nat.Prime 174763 := by
  apply pratt 174763 17 18 [2,3,3,7,19,73]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr44617 : Nat.Prime 44617 := by
  apply pratt 44617 5 16 [2,2,2,3,11,13,13]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr178469 : Nat.Prime 178469 := by
  apply pratt 178469 2 18 [2,2,44617]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime pr44617 (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr178481 : Nat.Prime 178481 := by
  apply pratt 178481 3 18 [2,2,2,2,5,23,97]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr228469 : Nat.Prime 228469 := by
  apply pratt 228469 6 18 [2,2,3,79,241]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr228479 : Nat.Prime 228479 := by
  apply pratt 228479 11 18 [2,71,1609]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr7450169 : Nat.Prime 7450169 := by
  apply pratt 7450169 6 23 [2,2,2,11,31,2731]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr7450171 : Nat.Prime 7450171 := by
  apply pratt 7450171 3 23 [2,3,5,7,13,2729]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr59652323 : Nat.Prime 59652323 := by
  apply pratt 59652323 2 26 [2,6197,4813]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr2147483629 : Nat.Prime 2147483629 := by
  apply pratt 2147483629 2 31 [2,2,3,3,59652323]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime pr59652323 (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr2147483647 : Nat.Prime 2147483647 := by
  apply pratt 2147483647 7 31 [2,3,3,7,11,31,151,331]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr10321 : Nat.Prime 10321 := by
  apply pratt 10321 7 14 [2,2,2,2,3,5,43]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr94151 : Nat.Prime 94151 := by
  apply pratt 94151 7 17 [2,5,5,7,269]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr380919128633 : Nat.Prime 380919128633 := by
  apply pratt 380919128633 5 39 [2,2,2,7,7,94151,10321]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime pr94151 (all_cons_prime pr10321 (by simp))))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr761838257267 : Nat.Prime 761838257267 := by
  apply pratt 761838257267 2 40 [2,380919128633]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime pr380919128633 (by simp)))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr761838257287 : Nat.Prime 761838257287 := by
  apply pratt 761838257287 3 40 [2,3,3,29,67,2551,8539]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr285517955573761 : Nat.Prime 285517955573761 := by
  apply pratt 285517955573761 57 49 [2,2,2,2,2,2,2,2,2,2,2,3,5,7,13,17,97,241,257]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr768614336404564613 : Nat.Prime 768614336404564613 := by
  apply pratt 768614336404564613 2 60 [2,2,673,285517955573761]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime pr285517955573761 (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem pr768614336404564651 : Nat.Prime 768614336404564651 := by
  apply pratt 768614336404564651 3 60 [2,3,5,5,7,11,13,31,41,61,151,331,1321]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))))))))
  all_goals decide +kernel


theorem consecutive {p q : ℕ} (ds : List ℕ) (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (w : ∀ i : ℕ, i < q-(p+1) →
      let z := p+1+i
      let d := ds[i]?.getD 1
      1 < d ∧ d < z ∧ d ∣ z) :
    p.Prime ∧ q.Prime ∧ p < q ∧ ∀ k ∈ Ioo p q, ¬ k.Prime := by
  refine ⟨hp,hq,lt,?_⟩
  intro k hk pk
  obtain ⟨l,h⟩ := mem_Ioo.mp hk
  have v := w (k-(p+1)) (by omega)
  dsimp only at v
  rw [Nat.add_sub_of_le (show p+1 ≤ k by omega)] at v
  exact v.1.ne' ((Nat.prime_def_lt.mp pk).2 _ v.2.1 v.2.2)

lemma pair3 : Nat.Prime 3 ∧ Nat.Prime 5 ∧ 3 < 5 ∧
    ∀ k ∈ Ioo 3 5, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair5 : Nat.Prime 5 ∧ Nat.Prime 7 ∧ 5 < 7 ∧
    ∀ k ∈ Ioo 5 7, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair11 : Nat.Prime 11 ∧ Nat.Prime 13 ∧ 11 < 13 ∧
    ∀ k ∈ Ioo 11 13, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair29 : Nat.Prime 29 ∧ Nat.Prime 31 ∧ 29 < 31 ∧
    ∀ k ∈ Ioo 29 31, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair31 : Nat.Prime 31 ∧ Nat.Prime 37 ∧ 31 < 37 ∧
    ∀ k ∈ Ioo 31 37, ¬ k.Prime :=
  consecutive [2,3,2,5,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair53 : Nat.Prime 53 ∧ Nat.Prime 59 ∧ 53 < 59 ∧
    ∀ k ∈ Ioo 53 59, ¬ k.Prime :=
  consecutive [2,5,2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair59 : Nat.Prime 59 ∧ Nat.Prime 61 ∧ 59 < 61 ∧
    ∀ k ∈ Ioo 59 61, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair61 : Nat.Prime 61 ∧ Nat.Prime 67 ∧ 61 < 67 ∧
    ∀ k ∈ Ioo 61 67, ¬ k.Prime :=
  consecutive [2,3,2,5,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair79 : Nat.Prime 79 ∧ Nat.Prime 83 ∧ 79 < 83 ∧
    ∀ k ∈ Ioo 79 83, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair83 : Nat.Prime 83 ∧ Nat.Prime 89 ∧ 83 < 89 ∧
    ∀ k ∈ Ioo 83 89, ¬ k.Prime :=
  consecutive [2,5,2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair89 : Nat.Prime 89 ∧ Nat.Prime 97 ∧ 89 < 97 ∧
    ∀ k ∈ Ioo 89 97, ¬ k.Prime :=
  consecutive [2,7,2,3,2,5,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair103 : Nat.Prime 103 ∧ Nat.Prime 107 ∧ 103 < 107 ∧
    ∀ k ∈ Ioo 103 107, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair113 : Nat.Prime 113 ∧ Nat.Prime 127 ∧ 113 < 127 ∧
    ∀ k ∈ Ioo 113 127, ¬ k.Prime :=
  consecutive [2,5,2,3,2,7,2,11,2,3,2,5,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair163 : Nat.Prime 163 ∧ Nat.Prime 167 ∧ 163 < 167 ∧
    ∀ k ∈ Ioo 163 167, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair173 : Nat.Prime 173 ∧ Nat.Prime 179 ∧ 173 < 179 ∧
    ∀ k ∈ Ioo 173 179, ¬ k.Prime :=
  consecutive [2,5,2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair211 : Nat.Prime 211 ∧ Nat.Prime 223 ∧ 211 < 223 ∧
    ∀ k ∈ Ioo 211 223, ¬ k.Prime :=
  consecutive [2,3,2,5,2,7,2,3,2,13,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair317 : Nat.Prime 317 ∧ Nat.Prime 331 ∧ 317 < 331 ∧
    ∀ k ∈ Ioo 317 331, ¬ k.Prime :=
  consecutive [2,11,2,3,2,17,2,5,2,3,2,7,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair359 : Nat.Prime 359 ∧ Nat.Prime 367 ∧ 359 < 367 ∧
    ∀ k ∈ Ioo 359 367, ¬ k.Prime :=
  consecutive [2,19,2,3,2,5,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair1549 : Nat.Prime 1549 ∧ Nat.Prime 1553 ∧ 1549 < 1553 ∧
    ∀ k ∈ Ioo 1549 1553, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair1747 : Nat.Prime 1747 ∧ Nat.Prime 1753 ∧ 1747 < 1753 ∧
    ∀ k ∈ Ioo 1747 1753, ¬ k.Prime :=
  consecutive [2,3,2,17,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair2347 : Nat.Prime 2347 ∧ Nat.Prime 2351 ∧ 2347 < 2351 ∧
    ∀ k ∈ Ioo 2347 2351, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair2683 : Nat.Prime 2683 ∧ Nat.Prime 2687 ∧ 2683 < 2687 ∧
    ∀ k ∈ Ioo 2683 2687, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair2729 : Nat.Prime 2729 ∧ Nat.Prime 2731 ∧ 2729 < 2731 ∧
    ∀ k ∈ Ioo 2729 2731, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair2819 : Nat.Prime 2819 ∧ Nat.Prime 2833 ∧ 2819 < 2833 ∧
    ∀ k ∈ Ioo 2819 2833, ¬ k.Prime :=
  consecutive [2,7,2,3,2,5,2,11,2,3,2,19,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair3539 : Nat.Prime 3539 ∧ Nat.Prime 3541 ∧ 3539 < 3541 ∧
    ∀ k ∈ Ioo 3539 3541, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair3559 : Nat.Prime 3559 ∧ Nat.Prime 3571 ∧ 3559 < 3571 ∧
    ∀ k ∈ Ioo 3559 3571, ¬ k.Prime :=
  consecutive [2,3,2,7,2,5,2,3,2,43,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair6659 : Nat.Prime 6659 ∧ Nat.Prime 6661 ∧ 6659 < 6661 ∧
    ∀ k ∈ Ioo 6659 6661, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair8009 : Nat.Prime 8009 ∧ Nat.Prime 8011 ∧ 8009 < 8011 ∧
    ∀ k ∈ Ioo 8009 8011, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair9697 : Nat.Prime 9697 ∧ Nat.Prime 9719 ∧ 9697 < 9719 ∧
    ∀ k ∈ Ioo 9697 9719, ¬ k.Prime :=
  consecutive [2,3,2,89,2,31,2,3,2,17,2,7,2,3,2,11,2,5,2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

lemma pair30097 : Nat.Prime 30097 ∧ Nat.Prime 30103 ∧ 30097 < 30103 ∧
    ∀ k ∈ Ioo 30097 30103, ¬ k.Prime :=
  consecutive [2,3,2,31,2] pr30097 pr30103 (by decide) (by decide +kernel)

lemma pair111409 : Nat.Prime 111409 ∧ Nat.Prime 111427 ∧ 111409 < 111427 ∧
    ∀ k ∈ Ioo 111409 111427, ¬ k.Prime :=
  consecutive [2,3,2,43,2,5,2,3,2,7,2,67,2,3,2,5,2] pr111409 pr111427 (by decide) (by decide +kernel)

lemma pair131063 : Nat.Prime 131063 ∧ Nat.Prime 131071 ∧ 131063 < 131071 ∧
    ∀ k ∈ Ioo 131063 131071, ¬ k.Prime :=
  consecutive [2,5,2,3,2,53,2] pr131063 pr131071 (by decide) (by decide +kernel)

lemma pair174761 : Nat.Prime 174761 ∧ Nat.Prime 174763 ∧ 174761 < 174763 ∧
    ∀ k ∈ Ioo 174761 174763, ¬ k.Prime :=
  consecutive [2] pr174761 pr174763 (by decide) (by decide +kernel)

lemma pair178469 : Nat.Prime 178469 ∧ Nat.Prime 178481 ∧ 178469 < 178481 ∧
    ∀ k ∈ Ioo 178469 178481, ¬ k.Prime :=
  consecutive [2,317,2,3,2,5,2,13,2,3,2] pr178469 pr178481 (by decide) (by decide +kernel)

lemma pair228469 : Nat.Prime 228469 ∧ Nat.Prime 228479 ∧ 228469 < 228479 ∧
    ∀ k ∈ Ioo 228469 228479, ¬ k.Prime :=
  consecutive [2,3,2,7,2,5,2,3,2] pr228469 pr228479 (by decide) (by decide +kernel)

lemma pair7450169 : Nat.Prime 7450169 ∧ Nat.Prime 7450171 ∧ 7450169 < 7450171 ∧
    ∀ k ∈ Ioo 7450169 7450171, ¬ k.Prime :=
  consecutive [2] pr7450169 pr7450171 (by decide) (by decide +kernel)

lemma pair2147483629 : Nat.Prime 2147483629 ∧ Nat.Prime 2147483647 ∧ 2147483629 < 2147483647 ∧
    ∀ k ∈ Ioo 2147483629 2147483647, ¬ k.Prime :=
  consecutive [2,3,2,5843,2,5,2,3,2,7,2,2699,2,3,2,5,2] pr2147483629 pr2147483647 (by decide) (by decide +kernel)

lemma pair761838257267 : Nat.Prime 761838257267 ∧ Nat.Prime 761838257287 ∧ 761838257267 < 761838257287 ∧
    ∀ k ∈ Ioo 761838257267 761838257287, ¬ k.Prime :=
  consecutive [2,41,2,3,2,53,2,5,2,3,2,11,2,47,2,3,2,5,2] pr761838257267 pr761838257287 (by decide) (by decide +kernel)

lemma pair768614336404564613 : Nat.Prime 768614336404564613 ∧ Nat.Prime 768614336404564651 ∧ 768614336404564613 < 768614336404564651 ∧
    ∀ k ∈ Ioo 768614336404564613 768614336404564651, ¬ k.Prime :=
  consecutive [2,5,2,3,2,31,2,731371481,2,3,2,5,2,19,2,3,2,4488751,2,779649803,2,3,2,13,2,11,2,3,2,7,2,5,2,3,2,643,2] pr768614336404564613 pr768614336404564651 (by decide) (by decide +kernel)


-- Source: reductions/oeis-a364131.R2.H1.R1.lean
theorem successor_bounds {p : ℕ} (hp : p.Prime) :
    let q := Nat.nth Nat.Prime (Nat.primeCounting' p + 1)
    q.Prime ∧ p < q ∧ q ≤ 2*p ∧ (∀ t : ℕ, t.Prime → p < t → q ≤ t) := by
  let q := Nat.nth Nat.Prime (Nat.primeCounting' p + 1)
  have hmon := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h0 : Nat.nth Nat.Prime p.primeCounting' = p := Nat.nth_count hp
  have hlt : p < q := h0 ▸ hmon (Nat.lt_succ_self p.primeCounting')
  have least (t : ℕ) (htp : t.Prime) (ht : p < t) : q ≤ t := by
    have htidx : Nat.nth Nat.Prime t.primeCounting' = t := Nat.nth_count htp
    have idx : p.primeCounting' < t.primeCounting' := hmon.lt_iff_lt.mp (by rwa [h0,htidx])
    exact htidx ▸ hmon.monotone idx
  obtain ⟨t,htp,ht,htt⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,hlt,
    (least t htp ht).trans htt,least⟩

-- Credit: @yuka30240
-- Source: reductions/oeis-a350072.R1.lean
lemma geom_blocks (p a b : ℕ) :
    (∑ i ∈ range (a * b), p ^ i) =
      (∑ i ∈ range a, p ^ i) * ∑ j ∈ range b, (p ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    simp_rw [pow_add, ← mul_sum, ← pow_mul]
    ring

lemma row_dvd {p k : ℕ} (d : 3 ∣ k) :
    p^2+p+1 ∣ (∑ i ∈ range k, p^i) := by
  obtain ⟨v,rfl⟩ := d
  rw [geom_blocks]
  have g : (∑ i ∈ range 3, p^i) = p^2+p+1 := by simp [sum_range_succ]; ring
  rw [g]
  exact dvd_mul_right _ _

lemma nth_match {u q x : ℕ}
    (pair : u.Prime ∧ q.Prime ∧ u < q ∧ ∀ k ∈ Ioo u q, ¬ k.Prime)
    (px : x.Prime) (eq : Nat.nth Nat.Prime (Nat.primeCounting' x + 1) = q) : u = x := by
  obtain ⟨pu,pq,lt,gap⟩ := pair
  have hx := successor_bounds px
  have xq := lt_of_lt_of_eq hx.2.1 eq
  rcases lt_trichotomy x u with h|h|h
  · exact (lt.not_ge (eq.symm.le.trans (hx.2.2.2 u pu h))).elim
  · exact h.symm
  · exact (gap x (mem_Ioo.mpr ⟨h,xq⟩) px).elim

lemma successor_force {S : Finset ℕ} {e : ℕ → ℕ} {u q b : ℕ}
    (pr : ∀ p ∈ S, p.Prime)
    (pair : u.Prime ∧ q.Prime ∧ u < q ∧ ∀ k ∈ Ioo u q, ¬ k.Prime)
    (q3 : 3 < q)
    (d : q ∣ 3^b * ∏ v ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' v+1))^(2*e v)) :
    u ∈ S := by
  have pq := pair.2.1
  have no : ¬ q ∣ 3^b := fun h => q3.ne ((Nat.prime_dvd_prime_iff_eq
    pq Nat.prime_three).mp (pq.dvd_of_dvd_pow h)).symm
  obtain ⟨v,hv,w⟩ := (pq.prime.dvd_finsetProd_iff _).mp ((pq.dvd_mul.mp d).resolve_left no)
  have pv := pr v hv
  have eq := ((Nat.prime_dvd_prime_iff_eq pq (successor_bounds pv).1).mp (pq.dvd_of_dvd_pow w)).symm
  exact (nth_match pair pv eq).symm ▸ hv

lemma at_thirteen {S : Finset ℕ} {e : ℕ → ℕ} {b : ℕ}
    (pr : ∀ p ∈ S, p.Prime) (limit : e 11 ≤ 1)
    (pair : Nat.Prime 11 ∧ Nat.Prime 13 ∧ 11 < (13:ℕ) ∧ ∀ k ∈ Ioo 11 13, ¬ k.Prime) :
    ¬ 13^3 ∣ 3^b * ∏ v ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' v+1))^(2*e v) := by
  intro d
  have e11 : 11 ∈ S := successor_force pr pair (by decide)
    ((dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)).trans d)
  have cp : Nat.Coprime (13^3) (3^b) := ((show Nat.Coprime 13 3 by decide).pow_left _).pow_right _
  have dp := cp.dvd_of_dvd_mul_left d
  have nz (v : ℕ) (hv : v ∈ S) :
      (Nat.nth Nat.Prime (Nat.primeCounting' v+1))^(2*e v) ≠ 0 :=
    pow_ne_zero _ (successor_bounds (pr v hv)).1.ne_zero
  have pq : Nat.Prime 13 := by decide
  have ge := (pq.pow_dvd_iff_le_factorization (prod_ne_zero_iff.mpr nz)).mp dp
  rw [Nat.factorization_prod_apply nz, sum_eq_single_of_mem 11 e11] at ge
  · have eq : Nat.nth Nat.Prime (Nat.primeCounting' 11+1) = 13 := by
      have h := successor_bounds pair.1
      have le := h.2.2.2 13 pq (by decide)
      exact le.eq_or_lt.resolve_right fun lt => pair.2.2.2 _ (mem_Ioo.mpr ⟨h.2.1,lt⟩) h.1
    rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,pq.factorization_self,mul_one] at ge
    omega
  intro v hv ne
  apply Nat.factorization_eq_zero_of_not_dvd
  intro div
  have eq := ((Nat.prime_dvd_prime_iff_eq pq (successor_bounds (pr _ hv)).1).mp
    (pq.dvd_of_dvd_pow div)).symm
  exact ne (nth_match pair (pr v hv) eq).symm

lemma factor_form {a s : ℕ} (hs : 1 < s)
    (hd : (2^(2*a+2)-1)*sigma 1 (s^2) ∣ 3^(2*a+1)*
      ((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2) :
    (4^(a+1)-1)*(∏ p ∈ s.primeFactors, ∑ i ∈ range (2*s.factorization p+1), p^i) ∣
      3^(2*a+1) * ∏ v ∈ s.primeFactors, (Nat.nth Nat.Prime (Nat.primeCounting' v+1))^(2*s.factorization v) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (pow_ne_zero _ (by omega : s ≠ 0)), Nat.primeFactors_pow s (by decide : 2 ≠ 0),
    Nat.factorization_pow] at hd
  simp only [mul_one, Finsupp.smul_apply, smul_eq_mul] at hd
  have pow2 : 2^(2*a+2) = 4^(a+1) := by rw [show 2*a+2=2*(a+1) by ring,pow_mul]; rfl
  rw [pow2] at hd
  have qs : ((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2 =
      ∏ v ∈ s.primeFactors, (Nat.nth Nat.Prime (Nat.primeCounting' v+1))^(2*s.factorization v) := by
    change (∏ v ∈ s.primeFactors, (Nat.nth Nat.Prime (Nat.primeCounting' v+1))^s.factorization v)^2 = _
    rw [← prod_pow]
    apply prod_congr rfl
    intro p hp
    rw [← pow_mul,mul_comm (s.factorization p)]
  rwa [qs] at hd


set_option maxHeartbeats 2000000 in
lemma small_primes :
    ∀ r < 98, Nat.Prime r → r ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] : List ℕ) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma cycle_rule {S : Finset ℕ} {e : ℕ → ℕ} {a : ℕ} (ha : 0 < a) (pr : ∀ p ∈ S, p.Prime)
    (limit : e 11 ≤ 1)
    (reg : ∀ p ∈ ([3,5,11,29,31,53,59,61,79,83,89,103,113,163,173,211,317,359,1549,1747,2347,2683,2729,2819,3539,3559,6659,8009,9697,30097,111409,131063,174761,178469,228469,7450169,2147483629,761838257267,768614336404564613] : List ℕ), p ∈ S → 3 ∣ 2*e p+1)
    (hd : (4^(a+1)-1)*(∏ p ∈ S, ∑ i ∈ range (2*e p+1), p^i) ∣
      3^(2*a+1) * ∏ v ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' v+1))^(2*e v)) :
    97 < (a+1).minFac := by
  let G := fun p : ℕ => ∑ i ∈ range (2*e p+1), p^i
  have step {p u q : ℕ} (hp : p ∈ S) (mem : p ∈ ([3,5,11,29,31,53,59,61,79,83,89,103,113,163,173,211,317,359,1549,1747,2347,2683,2729,2819,3539,3559,6659,8009,9697,30097,111409,131063,174761,178469,228469,7450169,2147483629,761838257267,768614336404564613] : List ℕ))
      (pair : u.Prime ∧ q.Prime ∧ u < q ∧ ∀ k ∈ Ioo u q, ¬ k.Prime)
      (q3 : 3 < q) (d : q ∣ p^2+p+1) : u ∈ S := by
    have fd : q ∣ G p := d.trans (row_dvd (reg _ mem hp))
    exact successor_force (e:=e) (b:=2*a+1) pr pair q3
      (((fd.trans (dvd_prod_of_mem G hp)).trans (dvd_mul_left _ _)).trans hd)
  have edge3 (h : 3 ∈ S) : 11 ∈ S := step h (by decide) pair11 (by decide) (by decide +kernel)
  have edge5 (h : 5 ∈ S) : 29 ∈ S := step h (by decide) pair29 (by decide) (by decide +kernel)
  have edge11 (h : 11 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge29 (h : 29 ∈ S) : 61 ∈ S := step h (by decide) pair61 (by decide) (by decide +kernel)
  have edge31 (h : 31 ∈ S) : 317 ∈ S := step h (by decide) pair317 (by decide) (by decide +kernel)
  have edge53 (h : 53 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge59 (h : 59 ∈ S) : 3539 ∈ S := step h (by decide) pair3539 (by decide) (by decide +kernel)
  have edge61 (h : 61 ∈ S) : 89 ∈ S := step h (by decide) pair89 (by decide) (by decide +kernel)
  have edge79 (h : 79 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge83 (h : 83 ∈ S) : 359 ∈ S := step h (by decide) pair359 (by decide) (by decide +kernel)
  have edge89 (h : 89 ∈ S) : 8009 ∈ S := step h (by decide) pair8009 (by decide) (by decide +kernel)
  have edge103 (h : 103 ∈ S) : 3559 ∈ S := step h (by decide) pair3559 (by decide) (by decide +kernel)
  have edge113 (h : 113 ∈ S) : 11 ∈ S := step h (by decide) pair11 (by decide) (by decide +kernel)
  have edge163 (h : 163 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge173 (h : 173 ∈ S) : 30097 ∈ S := step h (by decide) pair30097 (by decide) (by decide +kernel)
  have edge211 (h : 211 ∈ S) : 29 ∈ S := step h (by decide) pair29 (by decide) (by decide +kernel)
  have edge317 (h : 317 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge359 (h : 359 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge1549 (h : 1549 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge1747 (h : 1747 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge2347 (h : 2347 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge2683 (h : 2683 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge2729 (h : 2729 ∈ S) : 7450169 ∈ S := step h (by decide) pair7450169 (by decide) (by decide +kernel)
  have edge2819 (h : 2819 ∈ S) : 59 ∈ S := step h (by decide) pair59 (by decide) (by decide +kernel)
  have edge3539 (h : 3539 ∈ S) : 29 ∈ S := step h (by decide) pair29 (by decide) (by decide +kernel)
  have edge3559 (h : 3559 ∈ S) : 29 ∈ S := step h (by decide) pair29 (by decide) (by decide +kernel)
  have edge6659 (h : 6659 ∈ S) : 29 ∈ S := step h (by decide) pair29 (by decide) (by decide +kernel)
  have edge8009 (h : 8009 ∈ S) : 6659 ∈ S := step h (by decide) pair6659 (by decide) (by decide +kernel)
  have edge9697 (h : 9697 ∈ S) : 29 ∈ S := step h (by decide) pair29 (by decide) (by decide +kernel)
  have edge30097 (h : 30097 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge111409 (h : 111409 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge131063 (h : 131063 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge174761 (h : 174761 ∈ S) : 31 ∈ S := step h (by decide) pair31 (by decide) (by decide +kernel)
  have edge178469 (h : 178469 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge228469 (h : 228469 ∈ S) : 111409 ∈ S := step h (by decide) pair111409 (by decide) (by decide +kernel)
  have edge7450169 (h : 7450169 ∈ S) : 61 ∈ S := step h (by decide) pair61 (by decide) (by decide +kernel)
  have edge2147483629 (h : 2147483629 ∈ S) : 5 ∈ S := step h (by decide) pair5 (by decide) (by decide +kernel)
  have edge761838257267 (h : 761838257267 ∈ S) : 11 ∈ S := step h (by decide) pair11 (by decide) (by decide +kernel)
  have edge768614336404564613 (h : 768614336404564613 ∈ S) : 29 ∈ S := step h (by decide) pair29 (by decide) (by decide +kernel)
  have no29 (h29 : 29 ∈ S) : False := by
    have h61 := edge29 h29
    have h6659 := edge8009 (edge89 (edge61 h61))
    have ss : ({29,61,6659} : Finset ℕ) ⊆ S := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    have hsmall : 13^3 ∣ ∏ p ∈ ({29,61,6659} : Finset ℕ), (p^2+p+1) := by decide +kernel
    have cg : (∏ p ∈ ({29,61,6659} : Finset ℕ), (p^2+p+1)) ∣
        ∏ p ∈ ({29,61,6659} : Finset ℕ), G p := by
      apply prod_dvd_prod_of_dvd
      intro p hp
      apply row_dvd
      refine reg _ ?_ (ss hp)
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> decide
    exact at_thirteen (b:=2*a+1) pr limit pair11
      ((((hsmall.trans cg).trans (prod_dvd_prod_of_subset _ _ G ss)).trans
        (dvd_mul_left _ _)).trans hd)
  have no61 (h61 : 61 ∈ S) : False := no29 (edge6659 (edge8009 (edge89 (edge61 h61))))
  have seed {r u q : ℕ} (dr : r ∣ a+1)
      (pair : u.Prime ∧ q.Prime ∧ u < q ∧ ∀ k ∈ Ioo u q, ¬ k.Prime)
      (q3 : 3 < q) (d : q ∣ 4^r-1) : u ∈ S :=
    successor_force (e:=e) (b:=2*a+1) pr pair q3
      (((d.trans (Nat.pow_sub_one_dvd_pow_sub_one 4 dr)).trans (dvd_mul_right _ _)).trans hd)
  by_contra! small
  have dr := Nat.minFac_dvd (a+1)
  have prr := Nat.minFac_prime (show a+1≠1 by omega)
  have ri := small_primes (a+1).minFac (by omega) prr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ri
  generalize (a+1).minFac = r at dr ri
  rcases ri with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no29 (edge5 (edge11 (edge3 (seed dr pair3 (by decide) (by decide +kernel)))))
  · exact no29 (edge5 (seed dr pair5 (by decide) (by decide +kernel)))
  · exact no29 (seed dr pair29 (by decide) (by decide +kernel))
  · exact no29 (edge5 (edge11 (edge113 (seed dr pair113 (by decide) (by decide +kernel)))))
  · exact no29 (edge5 (edge359 (edge83 (seed dr pair83 (by decide) (by decide +kernel)))))
  · exact no61 (edge7450169 (edge2729 (seed dr pair2729 (by decide) (by decide +kernel))))
  · exact no29 (edge5 (edge131063 (seed dr pair131063 (by decide) (by decide +kernel))))
  · exact no29 (edge5 (edge317 (edge31 (edge174761 (seed dr pair174761 (by decide) (by decide +kernel))))))
  · exact no29 (edge5 (edge178469 (seed dr pair178469 (by decide) (by decide +kernel))))
  · exact no29 (edge5 (edge53 (seed dr pair53 (by decide) (by decide +kernel))))
  · exact no29 (edge5 (edge2147483629 (seed dr pair2147483629 (by decide) (by decide +kernel))))
  · exact no29 (edge211 (seed dr pair211 (by decide) (by decide +kernel)))
  · exact no29 (edge5 (edge79 (seed dr pair79 (by decide) (by decide +kernel))))
  · exact no29 (edge9697 (seed dr pair9697 (by decide) (by decide +kernel)))
  · exact no29 (edge5 (edge2347 (seed dr pair2347 (by decide) (by decide +kernel))))
  · exact no29 (edge3559 (edge103 (seed dr pair103 (by decide) (by decide +kernel))))
  · exact no29 (edge3539 (edge59 (edge2819 (seed dr pair2819 (by decide) (by decide +kernel)))))
  · exact no29 (edge768614336404564613 (seed dr pair768614336404564613 (by decide) (by decide +kernel)))
  · exact no29 (edge5 (edge11 (edge761838257267 (seed dr pair761838257267 (by decide) (by decide +kernel)))))
  · exact no29 (edge5 (edge111409 (edge228469 (seed dr pair228469 (by decide) (by decide +kernel)))))
  · exact no29 (edge5 (edge1747 (seed dr pair1747 (by decide) (by decide +kernel))))
  · exact no29 (edge5 (edge2683 (seed dr pair2683 (by decide) (by decide +kernel))))
  · exact no29 (edge5 (edge163 (seed dr pair163 (by decide) (by decide +kernel))))
  · exact no29 (edge5 (edge30097 (edge173 (seed dr pair173 (by decide) (by decide +kernel)))))
  · exact no29 (edge5 (edge1549 (seed dr pair1549 (by decide) (by decide +kernel))))


theorem squarefree_min {a s : ℕ} (ha : 0 < a) (hs : 1 < s) (sf : Squarefree s)
    (hd : (2^(2*a+2)-1)*sigma 1 (s^2) ∣ 3^(2*a+1)*
      ((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2) :
    97 < (a+1).minFac := by
  have nz : s ≠ 0 := by omega
  have low := (Nat.squarefree_iff_factorization_le_one nz).mp sf
  refine cycle_rule (e:=s.factorization) ha (fun _ h => Nat.prime_of_mem_primeFactors h)
    (low _) ?_ (factor_form hs hd)
  intro p _ hp
  have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd nz
    (Nat.dvd_of_mem_primeFactors hp)
  have := low p
  omega

theorem exclusion {a s : ℕ} (ha : 0 < a) (hs : 1 < s) (ho : Odd s) (sf : Squarefree s)
    (small : (a+1).minFac ≤ 97) :
    ¬ OMA.S_oeis_a364131.InSeq (2^(2*a+1)*s^2) := by
  intro h
  have hk := Nat.lt_of_lt_of_le (show 1 < s^2 by nlinarith)
    (Nat.le_mul_of_pos_left (s^2) (by positivity : 0 < 2^(2*a+1)))
  exact small.not_gt (squarefree_min ha hs sf (OMA.R_oeis_a364131_R2.shift_constraint h hk ho rfl))

/-- The odd exponent of 2 is 2m−1, with no prime factor of m below 100. -/
def H1 : Prop := ∀ a s : ℕ, 0 < a → Odd s → 1 < s → 97 < (a+1).minFac →
    ¬ (2^(2*a+2)-1)*sigma 1 (s^2) ∣ 3^(2*a+1)*
      ((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2

/-- The odd root has a repeated prime in the finite obstruction set. -/
def H2 : Prop := ∀ a s : ℕ, 0 < a → Odd s → 1 < s → (a+1).minFac ≤ 97 →
    (2 ≤ s.factorization 11 ∨ ∃ p ∈ ([3,5,11,29,31,53,59,61,79,83,89,103,113,163,173,211,317,359,1549,1747,2347,2683,2729,2819,3539,3559,6659,8009,9697,30097,111409,131063,174761,178469,228469,7450169,2147483629,761838257267,768614336404564613] : List ℕ),
      2 ≤ s.factorization p ∧ ¬ 3 ∣ 2*s.factorization p+1) →
    ¬ (2^(2*a+2)-1)*sigma 1 (s^2) ∣ 3^(2*a+1)*
      ((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2

theorem main : H1 → H2 → OMA.R_oeis_a364131_R2.H2 := by
  intro h1 h2 a s ha ho hs hd
  rcases lt_or_ge 97 (a+1).minFac with large|small
  · exact h1 a s ha ho hs large hd
  apply h2 a s ha ho hs small _ hd
  by_contra! avoid
  refine small.not_gt (cycle_rule (e:=s.factorization) ha (fun _ h => Nat.prime_of_mem_primeFactors h)
    (by have := avoid.1; omega) ?_ (factor_form hs hd))
  intro p mem hp
  have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (by omega : s ≠ 0)
    (Nat.dvd_of_mem_primeFactors hp)
  by_cases big : 2 ≤ s.factorization p
  · exact avoid.2 p mem big
  omega

end OMA.R_oeis_a364131_R2_H2_R1
