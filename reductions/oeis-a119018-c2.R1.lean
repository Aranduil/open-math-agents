import OMAStatements.S_oeis_a119018_c2
import Mathlib

-- Reduction oeis-a119018-c2.R1
-- Credit: @thatoneguy006
/-!
Franklin T. Adams-Watters' A119018 question, with corrected seeds 1 and 2.
@j0an2's prime-lag criterion suggests looking for a prime dividing
both the new index and the preceding value. We isolate the even case,
and for odd primes use pure powers to force entire initial segments
of the corresponding progressions. See also the timing and parity
observations of @mattdax and @TheWaler.
-/

namespace OMA.R_oeis_a119018_c2_R1

open OMA.S_oeis_a119018_c2 (terms)

/-- The last value at the odd index i+2 is even arbitrarily late. -/
def H1 : Prop := ∀ B : ℕ, ∃ i : ℕ, B < i ∧ Odd i ∧ Even ((terms i).getLast?.getD 1)

/-- Each odd prime occurs to arbitrarily high pure powers. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → ∀ B : ℕ,
    ∃ k n : ℕ, B < k ∧ p ^ k ∈ terms n

lemma last_rule (i : ℕ) :
    (terms (i + 1)).getLast?.getD 1 =
      sInf {m : ℕ | 1 ≤ m ∧ m ∉ terms i ∧ Nat.gcd m (i + 3) ≠ 1 ∧
        Nat.gcd m ((terms i).getLast?.getD 1) ≠ 1} := by
  rw [terms, List.getLast?_append]
  rfl

lemma grow (i : ℕ) :
    terms (i + 1) = terms i ++ [(terms (i + 1)).getLast?.getD 1] := by
  rw [last_rule, terms]

lemma nontrivial_gcd {x y d : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y) :
    Nat.gcd x y ≠ 1 := by
  intro he
  have h := Nat.dvd_gcd hx hy
  rw [he] at h
  exact hd.ne' (Nat.eq_one_of_dvd_one h)

lemma valid_step (i : ℕ) (hi : 1 < (terms i).getLast?.getD 1) :
    1 < (terms (i + 1)).getLast?.getD 1 ∧
    (terms (i + 1)).getLast?.getD 1 ∉ terms i ∧
    Nat.gcd ((terms (i + 1)).getLast?.getD 1) (i + 3) ≠ 1 ∧
    Nat.gcd ((terms (i + 1)).getLast?.getD 1) ((terms i).getLast?.getD 1) ≠ 1 := by
  let v := (terms i).getLast?.getD 1
  let S := {m : ℕ | 1 ≤ m ∧ m ∉ terms i ∧ Nat.gcd m (i + 3) ≠ 1 ∧ Nat.gcd m v ≠ 1}
  let y := ((terms i).sum + 1) * ((i + 3) * v)
  have hv : 1 < v := hi
  have hy : (terms i).sum + 1 ≤ y :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  have hdiv : (i + 3) * v ∣ y := dvd_mul_left _ _
  have hmem : y ∈ S := by
    refine ⟨by omega, ?_, nontrivial_gcd (by omega : 1 < i + 3)
      ((dvd_mul_right _ _).trans hdiv) (dvd_refl _),
      nontrivial_gcd hv ((dvd_mul_left _ _).trans hdiv) (dvd_refl _)⟩
    intro h
    have := List.le_sum_of_mem h
    omega
  have hmin : sInf S ∈ S := Nat.sInf_mem ⟨y, hmem⟩
  obtain ⟨hp, hu, hn, hv'⟩ := hmin
  rw [last_rule]
  refine ⟨?_, hu, hn, hv'⟩
  change 1 < sInf S
  by_contra! hle
  have hone : sInf S = 1 := by omega
  rw [hone] at hn
  exact hn (Nat.gcd_one_left _)

lemma last_gt_one (i : ℕ) : 1 < (terms i).getLast?.getD 1 := by
  induction i with
  | zero => decide
  | succ i ih => exact (valid_step i ih).1

lemma stays {i j m : ℕ} (h : i ≤ j) (hm : m ∈ terms i) : m ∈ terms j := by
  induction h with
  | refl => exact hm
  | step _ ih =>
    rw [grow]
    exact List.mem_append.mpr (Or.inl ih)

lemma last_distinct {i j : ℕ} (h : i < j) :
    (terms (i + 1)).getLast?.getD 1 ≠ (terms (j + 1)).getLast?.getD 1 := by
  have hi : (terms (i + 1)).getLast?.getD 1 ∈ terms (i + 1) := by
    have hmem : (terms (i + 1)).getLast?.getD 1 ∈
        terms i ++ [(terms (i + 1)).getLast?.getD 1] :=
      List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
    rw [← grow i] at hmem
    exact hmem
  intro he
  rw [he] at hi
  exact (valid_step j (last_gt_one j)).2.1 (stays h hi)

lemma exceeds (m : ℕ) : ∃ B : ℕ, ∀ i ≥ B, m < (terms (i + 1)).getLast?.getD 1 := by
  induction m with
  | zero =>
    refine ⟨0, fun i _ => ?_⟩
    exact lt_trans Nat.zero_lt_one (last_gt_one _)
  | succ m ih =>
    obtain ⟨B, hb⟩ := ih
    by_cases he : ∃ j, (terms (j + 1)).getLast?.getD 1 = m + 1
    · obtain ⟨j, hj⟩ := he
      refine ⟨B + j + 1, fun i hi => ?_⟩
      have hne := last_distinct (by omega : j < i)
      rw [hj] at hne
      have := hb i (by omega)
      omega
    · refine ⟨B, fun i hi => ?_⟩
      have hne : (terms (i + 1)).getLast?.getD 1 ≠ m + 1 := fun h => he ⟨i, h⟩
      have := hb i hi
      omega

lemma smaller_already_used {i m : ℕ} (hm : 1 ≤ m)
    (hn : Nat.gcd m (i + 3) ≠ 1) (hv : Nat.gcd m ((terms i).getLast?.getD 1) ≠ 1)
    (hlt : m < (terms (i + 1)).getLast?.getD 1) : m ∈ terms i := by
  by_contra hu
  rw [last_rule] at hlt
  exact hlt.not_ge (Nat.sInf_le (s := {z : ℕ | 1 ≤ z ∧ z ∉ terms i ∧
    Nat.gcd z (i + 3) ≠ 1 ∧ Nat.gcd z ((terms i).getLast?.getD 1) ≠ 1}) ⟨hm, hu, hn, hv⟩)

lemma evens (h1 : H1) (m : ℕ) (hm : 2 ≤ m) (he : Even m) : ∃ n, m ∈ terms n := by
  obtain ⟨B, hb⟩ := exceeds m
  obtain ⟨i, hi, hi', hv⟩ := h1 B
  have hn : 2 ∣ i + 3 := by
    obtain ⟨k, hk⟩ := hi'
    exact ⟨k + 2, by omega⟩
  exact ⟨i, smaller_already_used (by omega)
    (nontrivial_gcd (by decide : 1 < 2) he.two_dvd hn)
    (nontrivial_gcd (by decide : 1 < 2) he.two_dvd hv.two_dvd) (hb i hi.le)⟩

lemma transfer {p k m z : ℕ} (hd : p ∣ m) (hg : Nat.gcd (p ^ k) z ≠ 1) :
    Nat.gcd m z ≠ 1 := by
  intro hc
  change Nat.Coprime m z at hc
  exact hg ((hc.of_dvd_left hd).pow_left k)

/-- At the first occurrence of the pure power, every smaller positive
multiple of p has passed both gcd tests and must already have occurred. -/
lemma initial_progression {p k m n : ℕ} (hm : 2 ≤ m) (hd : p ∣ m)
    (hlt : m < p ^ k) (hp : p ^ k ∈ terms n) : m ∈ terms n := by
  induction n with
  | zero =>
    rw [terms] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  | succ n ih =>
    rw [grow, List.mem_append, List.mem_singleton] at hp
    rcases hp with hold | he
    · exact stays (Nat.le_succ n) (ih hold)
    have hs := valid_step n (last_gt_one n)
    have hidx := hs.2.2.1
    have hprev := hs.2.2.2
    rw [← he] at hidx hprev
    rw [he] at hlt
    exact stays (Nat.le_succ n)
      (smaller_already_used (by omega) (transfer hd hidx) (transfer hd hprev) hlt)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a119018_c2.main := by
  intro h1 h2 m hm
  by_cases he : Even m
  · exact evens h1 m hm he
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have ho : Odd p := Nat.not_even_iff_odd.mp (fun h => he (h.trans_dvd hd))
  obtain ⟨k, n, hk, hmem⟩ := h2 p hp ho m
  have hlt : m < p ^ k :=
    hk.trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le k))
  exact ⟨n, initial_progression hm hd hlt hmem⟩

end OMA.R_oeis_a119018_c2_R1
