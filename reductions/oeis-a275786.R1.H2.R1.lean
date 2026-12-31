import OMAReductions.R_oeis_a275786_R1

/-!
# Prime factors in collisions of divisor products of triangular numbers

If a(m) = a(n) with 0 < m < n, neither index can be prime, and m cannot
divide n. Every odd prime divisor of d(d + 1), for every divisor d of n,
must already occur in a triangular factor indexed by a divisor of m.
In particular it is at most m + 1. The two remaining cases distinguish
coprime composite indices from indices with a common prime factor. In the
second case the products omit every shared divisor.

The sequence is due to Jaroslav Krizek. The formal statement is due to
@mradon1337. The parent reduction is due to @SebasBlackburn.
-/

namespace OMA.R_oeis_a275786_R1_H2_R1
open OMA.S_oeis_a275786

private theorem twice_T (d : ℕ) : T d * 2 = d * (d + 1) :=
  Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)

private theorem T_strict : StrictMono T := by
  apply strictMono_nat_of_lt_succ
  intro d
  nlinarith [twice_T d, twice_T (d + 1)]

private theorem T_pos {d : ℕ} (hd : 0 < d) : 0 < T d := by
  simpa [T] using T_strict hd

private theorem subprod {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.divisors) :
    (∏ d ∈ s, T d) ≤ a n :=
  Finset.prod_le_prod_of_subset_of_one_le' hs fun _ hd _ => T_pos (Nat.pos_of_mem_divisors hd)

private theorem lower {n : ℕ} (hn : 0 < n) : T n ≤ a n := by
  simpa using subprod (Finset.singleton_subset_iff.mpr (Nat.mem_divisors_self n hn.ne'))

private theorem prime_value {p : ℕ} (hp : p.Prime) : a p = T p := by
  rw [a,hp.prod_divisors]
  simp [T]

private theorem factor_bound {p m : ℕ} (hp : p.Prime) (h : p ∣ a m) : p ≤ m + 1 := by
  obtain ⟨d, hd, ht⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) T).mp h
  have divides : p ∣ d * (d + 1) := twice_T d ▸ dvd_mul_of_dvd_left ht 2
  have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)
  rcases hp.dvd_mul.mp divides with hd' | hd'
  · have := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hd'
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos d) hd'
    omega

theorem prime_factor_bound_of_collision {m n : ℕ} (hm : 0 < m) (eq : a m = a n) :
    ∀ d ∈ n.divisors, ∀ p : ℕ, p.Prime → p ∣ d * (d + 1) → p ≤ m + 1 := by
  intro d hd p hp hh
  rw [← twice_T] at hh
  rcases hp.dvd_mul.mp hh with h | h
  · apply factor_bound hp
    rw [eq]
    exact h.trans (Finset.dvd_prod_of_mem T hd)
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega

theorem lt_of_proper_divisor {m n : ℕ} (hm : 0 < m) (lt : m < n) (dv : m ∣ n) :
    a m < a n := by
  have nn : 0 < n := by omega
  have ext : insert n m.divisors ⊆ n.divisors :=
    Finset.insert_subset (Nat.mem_divisors_self n nn.ne') (Nat.divisors_subset_of_dvd nn.ne' dv)
  have big := subprod ext
  have miss : n ∉ m.divisors := fun h => (Nat.not_le.mpr lt)
    (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors h))
  rw [Finset.prod_insert miss] at big
  have am : 0 < a m := lt_of_lt_of_le (T_pos hm) (lower hm)
  have tn : 1 < T n := by
    have h := T_strict (show 1 < n by omega)
    simpa [T] using h
  change T n * a m ≤ a n at big
  nlinarith

theorem composite_incomparable_of_collision {m n : ℕ} (hm : 0 < m) (lt : m < n)
    (eq : a m = a n) : ¬ m.Prime ∧ ¬ n.Prime ∧ ¬ m ∣ n := by
  have nn : 0 < n := by omega
  have ns := Nat.mem_divisors_self n nn.ne'
  refine ⟨?_,?_,fun dv => (lt_of_proper_divisor hm lt dv).ne eq⟩
  · intro pm
    have h := (T_strict lt).trans_le (lower nn)
    exact h.ne ((prime_value pm).symm.trans eq)
  · intro pn
    by_cases small : n ≤ 3
    · interval_cases n <;> interval_cases m <;> revert eq <;> decide +kernel
    have hnm := prime_factor_bound_of_collision hm eq n ns n pn (Nat.dvd_mul_right n (n + 1))
    have en : n = m + 1 := by omega
    have even : 2 ∣ m := by
      have ho := pn.eq_two_or_odd
      omega
    have h2 : 2 ∈ m.divisors := Nat.mem_divisors.mpr ⟨even,hm.ne'⟩
    have m2 : m ≠ 2 := by omega
    have both : ({m,2} : Finset ℕ) ⊆ m.divisors := by
      simp [Finset.insert_subset_iff,Nat.mem_divisors_self m hm.ne',h2]
    have gap := subprod both
    simp [m2] at gap
    have three : T 2 = 3 := by decide
    rw [three,eq,prime_value pn] at gap
    have h₁ := twice_T m
    have h₂ := twice_T n
    subst n
    nlinarith

theorem cancel_common_divisors {m n : ℕ} (eq : a m = a n) :
    (∏ d ∈ m.divisors \ n.divisors, T d) = ∏ d ∈ n.divisors \ m.divisors, T d := by
  have left := Finset.prod_inter_mul_prod_sdiff m.divisors n.divisors T
  have right := Finset.prod_inter_mul_prod_sdiff n.divisors m.divisors T
  rw [Finset.inter_comm n.divisors m.divisors] at right
  have pos : 0 < ∏ d ∈ m.divisors ∩ n.divisors, T d :=
    Finset.prod_pos fun d hd => T_pos (Nat.pos_of_mem_divisors (Finset.mem_inter.mp hd).1)
  exact Nat.eq_of_mul_eq_mul_left pos (left.trans (eq.trans right.symm))

def H1 : Prop := ∀ m n : ℕ, 0 < m → m < n → 25 < n →
    ¬ m.Prime → ¬ n.Prime → ¬ m ∣ n → m.Coprime n →
    (∀ d ∈ n.divisors, ∀ p : ℕ, p.Prime → p ∣ d * (d + 1) → p ≤ m + 1) →
    a m ≠ a n

def H2 : Prop := ∀ m n : ℕ, 0 < m → m < n → 25 < n →
    ¬ m.Prime → ¬ n.Prime → ¬ m ∣ n → ¬ m.Coprime n →
    (∀ d ∈ n.divisors, ∀ p : ℕ, p.Prime → p ∣ d * (d + 1) → p ≤ m + 1) →
    (∏ d ∈ m.divisors \ n.divisors, T d) ≠ ∏ d ∈ n.divisors \ m.divisors, T d

theorem main : H1 → H2 → OMA.R_oeis_a275786_R1.H2 := by
  intro h₁ h₂
  have no {m n : ℕ} (hm : 0 < m) (lt : m < n) (hn : 25 < n) (eq : a m = a n) : False := by
    obtain ⟨cm, cn, dv⟩ := composite_incomparable_of_collision hm lt eq
    by_cases cop : m.Coprime n
    · exact h₁ m n hm lt hn cm cn dv cop (prime_factor_bound_of_collision hm eq) eq
    · exact h₂ m n hm lt hn cm cn dv cop (prime_factor_bound_of_collision hm eq) (cancel_common_divisors eq)
  intro m n hm hn large eq
  rcases lt_trichotomy m n with lt | same | gt
  · exact False.elim (no hm lt (by omega) eq)
  · exact same
  · exact False.elim (no hn gt (by omega) eq.symm)

end OMA.R_oeis_a275786_R1_H2_R1
