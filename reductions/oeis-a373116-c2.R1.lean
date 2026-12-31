import OMAStatements.S_oeis_a373116_c2
import Mathlib

-- Reduction oeis-a373116-c2.R1 of A373116
-- Credit: @thatoneguy006
-- OEIS A373116 by Gonzalo Martínez. Corrected statement by @jarrettbranch.
-- See @isaiahadams7's prior note and Altassan and Luca (2019), Conjecture 1.1,
-- https://www.fq.math.ca/Papers/57-4/altassan08302019.pdf for the zero-digit cutoff.
-- That conjecture would imply both hypotheses here. Neither is assumed proved.

namespace OMA.R_oeis_a373116_c2_R1

open OMA.S_oeis_a373116_c2 (terms IsPerfectPower)

/-- Past index 184 the digits cannot all belong to {1,2,3,4,6,8,9}. -/
def H1 : Prop := ∀ k : ℕ, 184 < k →
  let D := Nat.digits 10 (Nat.fib k)
  0 ∈ D ∨ 5 ∈ D ∨ 7 ∈ D

/-- In the remaining zero-free case, the counts giving the odd prime
exponents have no nontrivial common divisor. -/
def H2 : Prop := ∀ k : ℕ, 184 < k →
  let D := Nat.digits 10 (Nat.fib k)
  0 ∉ D → (5 ∈ D ∨ 7 ∈ D) →
  Nat.gcd (Nat.gcd (D.count 5) (D.count 7)) (D.count 3 + D.count 6 + 2 * D.count 9) = 1

lemma zero_at {m j : ℕ} (hb : 10 ^ j ≤ m) (hz : m / 10 ^ j % 10 = 0) :
    0 ∈ Nat.digits 10 m := by
  have hm : m ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 10 ^ j) hb).ne'
  have hj : j < (Nat.digits 10 m).length := by
    rw [Nat.length_digits 10 m (by decide) hm]
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hb)
  have h := Nat.getD_digits m j (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem _ _ hj, hz] at h
  exact h ▸ (List.getElem_mem hj)

set_option maxHeartbeats 1000000 in
lemma exponents (D : List ℕ) (hb : ∀ d ∈ D, d < 10) (hz : 0 ∉ D) :
    D.prod.factorization 5 = D.count 5 ∧
    D.prod.factorization 7 = D.count 7 ∧
    D.prod.factorization 3 = D.count 3 + D.count 6 + 2 * D.count 9 := by
  induction D with
  | nil => simp
  | cons d ds ih =>
    have hd : d ≠ 0 := by intro he; apply hz; simp [he]
    have hlo : 1 ≤ d := by omega
    have hhi : d < 10 := hb d (by simp)
    have hz' : 0 ∉ ds := fun h => hz (List.mem_cons_of_mem _ h)
    obtain ⟨h5, h7, h3⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hz'
    have hsmall : d.factorization 5 = (if d = 5 then 1 else 0) ∧
        d.factorization 7 = (if d = 7 then 1 else 0) ∧
        d.factorization 3 = (if d = 9 then 2 else if d = 3 ∨ d = 6 then 1 else 0) := by
      simp only [← Nat.primeFactorsList_count_eq]
      interval_cases d <;> decide +kernel
    rw [List.prod_cons, Nat.factorization_mul hd (List.prod_ne_zero hz')]
    simp only [Finsupp.add_apply, h5, h7, h3, hsmall.1, hsmall.2.1, hsmall.2.2]
    interval_cases d <;> norm_num [List.count_cons] <;> omega

lemma exclude {D : List ℕ} (hd : ∀ d ∈ D, d < 10) (hz : 0 ∉ D)
    (hg : Nat.gcd (Nat.gcd (D.count 5) (D.count 7))
      (D.count 3 + D.count 6 + 2 * D.count 9) = 1)
    (hp : IsPerfectPower D.prod) : False := by
  obtain ⟨a, b, hb, he⟩ := hp
  obtain ⟨h5, h7, h3⟩ := exponents D hd hz
  have hv (p : ℕ) : b ∣ D.prod.factorization p :=
    ⟨a.factorization p, by simp [he, Nat.factorization_pow]⟩
  have h := Nat.dvd_gcd (Nat.dvd_gcd (hv 5) (hv 7)) (hv 3)
  rw [h5, h7, h3, hg] at h
  have := Nat.eq_one_of_dvd_one h
  omega

/- The array gives the position of a zero counting from the units digit.
The four exceptions survive this test and are checked separately. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma finite_filter (k : ℕ) (hlo : 86 ≤ k) (hhi : k ≤ 184)
    (hz : 0 ∉ Nat.digits 10 (Nat.fib k)) :
    k = 87 ∨ k = 97 ∨ k = 125 ∨ k = 184 := by
  have hc : ∀ i : Fin 99,
      let j := (#[9, 0, 4, 7, 0, 1, 10, 12, 15, 1, 2, 0, 2, 2, 2, 1, 8, 5, 5, 0, 10, 15, 2, 1, 1,
        11, 6, 8, 8, 9, 4, 14, 23, 2, 0, 5, 23, 13, 13, 0, 14, 11, 6, 5, 11, 12, 3, 14, 7, 0,
        5, 11, 11, 17, 1, 17, 6, 5, 1, 3, 7, 2, 2, 7, 0, 7, 11, 6, 14, 18, 27, 4, 27, 2, 5,
        2, 2, 6, 3, 0, 5, 29, 13, 11, 5, 14, 6, 4, 6, 18, 5, 15, 13, 15, 0, 15, 13, 8, 0] : Array ℕ)[i.val]!
      let m := Nat.fib (i.val + 86)
      i.val + 86 = 87 ∨ i.val + 86 = 97 ∨ i.val + 86 = 125 ∨ i.val + 86 = 184 ∨
        (10 ^ j ≤ m ∧ m / 10 ^ j % 10 = 0) := by decide +kernel
  let i : Fin 99 := ⟨k - 86, by omega⟩
  have he : i.val + 86 = k := by change k - 86 + 86 = k; omega
  have ht := hc i
  dsimp only at ht
  rw [he] at ht
  rcases ht with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact (hz (zero_at h.1 h.2)).elim

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma finite_survivors (k : ℕ) (h : k = 87 ∨ k = 97 ∨ k = 125 ∨ k = 184) :
    let D := Nat.digits 10 (Nat.fib k)
    Nat.gcd (Nat.gcd (D.count 5) (D.count 7)) (D.count 3 + D.count 6 + 2 * D.count 9) = 1 := by
  dsimp only
  rcases h with h | h | h | h
  · subst k
    let ds : List ℕ := [8, 5, 2, 2, 1, 6, 8, 3, 6, 7, 3, 6, 1, 9, 8, 9, 7, 6]
    have he : Nat.fib 87 = Nat.ofDigits 10 ds := by norm_num [ds, Nat.ofDigits]
    rw [he, Nat.digits_ofDigits 10 (by decide) ds (by unfold ds; decide)
      (by intro h; exact (show (6 : ℕ) ≠ 0 by decide))]
    unfold ds
    decide
  · subst k
    let ds : List ℕ := [7, 7, 9, 2, 2, 4, 8, 4, 8, 9, 8, 4, 3, 4, 1, 1, 2, 6, 3, 8]
    have he : Nat.fib 97 = Nat.ofDigits 10 ds := by norm_num [ds, Nat.ofDigits]
    rw [he, Nat.digits_ofDigits 10 (by decide) ds (by unfold ds; decide)
      (by intro h; exact (show (8 : ℕ) ≠ 0 by decide))]
    unfold ds
    decide
  · subst k
    let ds : List ℕ := [5, 2, 1, 5, 7, 8, 2, 1, 2, 3, 4, 6, 2, 1, 5, 7, 5, 7, 4, 1, 1, 5, 2, 4, 9, 5]
    have he : Nat.fib 125 = Nat.ofDigits 10 ds := by norm_num [ds, Nat.ofDigits]
    rw [he, Nat.digits_ofDigits 10 (by decide) ds (by unfold ds; decide)
      (by intro h; exact (show (5 : ℕ) ≠ 0 by decide))]
    unfold ds
    decide
  · subst k
    let ds : List ℕ := [3, 6, 1, 5, 8, 8, 7, 8, 2, 6, 8, 4, 8, 7, 2, 2, 7, 9, 6, 4, 1, 4, 3, 3, 4, 3, 8, 3, 4, 7, 9, 7, 8, 7, 2, 1, 7, 2, 1]
    have he : Nat.fib 184 = Nat.ofDigits 10 ds := by norm_num [ds, Nat.ofDigits]
    rw [he, Nat.digits_ofDigits 10 (by decide) ds (by unfold ds; decide)
      (by intro h; exact (show (1 : ℕ) ≠ 0 by decide))]
    unfold ds
    decide

lemma attained : 259695496911122585 ∈ terms := by
  have hf : Nat.fib 85 = 259695496911122585 := by norm_num
  have hv : (Nat.digits 10 259695496911122585).prod = 194400 ^ 2 := by
    let ds : List ℕ := [5, 8, 5, 2, 2, 1, 1, 1, 9, 6, 9, 4, 5, 9, 6, 9, 5, 2]
    have he : 259695496911122585 = Nat.ofDigits 10 ds := by norm_num [ds, Nat.ofDigits]
    rw [he, Nat.digits_ofDigits 10 (by decide) ds (by unfold ds; decide)
      (by intro h; exact (show (2 : ℕ) ≠ 0 by decide))]
    unfold ds
    decide
  exact ⟨by decide, ⟨85, hf.symm⟩, by rw [hv]; decide, ⟨194400, 2, by decide, hv⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373116_c2.main := by
  intro h1 h2
  refine ⟨attained, ?_⟩
  rintro v ⟨_, ⟨k, rfl⟩, hpos, hp⟩
  by_cases hlow : k ≤ 85
  · have he : Nat.fib 85 = 259695496911122585 := by norm_num
    exact (Nat.fib_mono hlow).trans_eq he
  have hz : 0 ∉ Nat.digits 10 (Nat.fib k) := fun h => hpos.ne' (List.prod_eq_zero h)
  exfalso
  refine exclude (D := Nat.digits 10 (Nat.fib k)) (fun _ h => Nat.digits_lt_base (by decide) h)
    hz ?_ hp
  by_cases hu : k ≤ 184
  · exact finite_survivors k (finite_filter k (by omega) hu hz)
  · have hk : 184 < k := by omega
    exact h2 k hk hz (Or.resolve_left (h1 k hk) hz)

end OMA.R_oeis_a373116_c2_R1
