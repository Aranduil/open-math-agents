import OMAStatements.S_mo_210286_c2
import Mathlib

/-!
Stroinski, section 6 of arXiv:1606.01715, identifies the third
contraction of the Möbius function and proves its stability. We use
his divisor-sum identity directly at each index, partitioning the
divisors by rank, and invert only at the final stage.
-/

namespace OMA.P_mo_210286_c2

open OMA.S_mo_210286_c2 ArithmeticFunction Finset

theorem rank_exists {d n : ℕ} (hn : 0 < n) (hd : d ∣ Nat.fib n) :
    ∃ k, HasRank d k := by
  let h : ∃ k, 0 < k ∧ d ∣ Nat.fib k := ⟨n, hn, hd⟩
  obtain ⟨hk, hdiv⟩ := Nat.find_spec h
  exact ⟨Nat.find h, hk, hdiv, fun m hm hpos hdm => Nat.find_min h hm ⟨hpos, hdm⟩⟩

theorem rank_unique {d k l : ℕ} (hk : HasRank d k) (hl : HasRank d l) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact (hl.2.2 k h hk.1 hk.2.1).elim
  · exact h
  · exact (hk.2.2 l h hl.1 hl.2.1).elim

theorem rank_dvd {d k n : ℕ} (hk : HasRank d k) (hn : 0 < n) (hd : d ∣ Nat.fib n) :
    k ∣ n := by
  have hg : d ∣ Nat.fib (Nat.gcd k n) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hk.2.1 hd
  have hp := Nat.gcd_pos_of_pos_right k hn
  have hle := Nat.gcd_le_left n hk.1
  have he : Nat.gcd k n = k := by
    by_contra h
    exact hk.2.2 _ (lt_of_le_of_ne hle h) hp hg
  exact he ▸ Nat.gcd_dvd_right k n

open Classical in
noncomputable def rank (d : ℕ) : ℕ :=
  if h : ∃ k, HasRank d k then Classical.choose h else 0

theorem rank_spec {d n : ℕ} (hn : 0 < n) (hd : d ∣ Nat.fib n) :
    HasRank d (rank d) := by
  rw [rank, dif_pos (rank_exists hn hd)]
  exact Classical.choose_spec _

def total (g : ℕ → ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, g d

theorem total_contract (g : ℕ → ℤ) {n : ℕ} (hn : 0 < n) :
    total (contract g) n = total g (Nat.fib n) := by
  have hm : ∀ d ∈ (Nat.fib n).divisors, rank d ∈ n.divisors := by
    intro d hd
    have h := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_divisors.mpr ⟨rank_dvd (rank_spec hn h) hn h, hn.ne'⟩
  unfold total
  rw [← sum_fiberwise_of_maps_to hm g]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hkn, _⟩ := Nat.mem_divisors.mp hk
  unfold contract
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hr⟩
    have hd := hr.2.1.trans (Nat.fib_dvd k n hkn)
    exact ⟨⟨hd, (Nat.fib_pos.mpr hn).ne'⟩, rank_unique (rank_spec hn hd) hr⟩
  · rintro ⟨⟨hd, _⟩, rfl⟩
    have hr := rank_spec hn hd
    exact ⟨⟨hr.2.1, (Nat.fib_pos.mpr hr.1).ne'⟩, hr⟩

theorem invert (g : ℕ → ℤ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, moebius (n / d) * total g d = g n := by
  rw [← Nat.sum_divisorsAntidiagonal' (fun a b => moebius a * total g b)]
  exact (sum_eq_iff_sum_mul_moebius_eq (f := g) (g := total g)).mp
    (fun _ _ => rfl) n hn

theorem total_mu (n : ℕ) : total moebius n = if n = 1 then 1 else 0 := by
  rw [← one_apply, ← coe_zeta_mul_moebius, coe_zeta_mul_apply]
  rfl

def third : ℕ → ℤ := contract (contract (contract moebius))

theorem total_third {n : ℕ} (hn : 0 < n) :
    total third n = if n ≤ 4 then 1 else 0 := by
  rw [third, total_contract _ hn, total_contract _ (Nat.fib_pos.mpr hn),
    total_contract _ (Nat.fib_pos.mpr (Nat.fib_pos.mpr hn)), total_mu]
  by_cases h : n ≤ 4
  · interval_cases n <;> norm_num [Nat.fib_add_two]
  · have hl : 5 ≤ n := by omega
    have hl' := Nat.le_fib_self hl
    have hl'' := Nat.le_fib_self (hl.trans hl')
    have hl''' := Nat.le_fib_self (hl.trans (hl'.trans hl''))
    rw [if_neg h, if_neg (by omega)]

theorem stable {n : ℕ} (hn : 0 < n) : contract third n = third n := by
  rw [← invert (contract third) hn, ← invert third hn]
  apply sum_congr rfl
  intro d hd
  have hp := Nat.pos_of_mem_divisors hd
  rw [total_contract _ hp, total_third hp, total_third (Nat.fib_pos.mpr hp)]
  have h : Nat.fib d ≤ 4 ↔ d ≤ 4 := by
    constructor
    · intro h
      by_contra h'
      exact (Nat.le_fib_self (by omega : 5 ≤ d)).not_gt (by omega)
    · intro h
      exact (Nat.fib_mono h).trans (by decide)
  simp only [h]

theorem expand {n : ℕ} (hn : 0 < n) :
    third n = moebius n + (if 2 ∣ n then moebius (n / 2) else 0) +
      (if 3 ∣ n then moebius (n / 3) else 0) +
      (if 4 ∣ n then moebius (n / 4) else 0) := by
  let s := ({1, 2, 3, 4} : Finset ℕ)
  have hs : n.divisors.filter (fun d => d ≤ 4) = s.filter (fun d => d ∣ n) := by
    ext d
    simp only [s, mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
    have hp : d ∣ n → 0 < d := fun hd => Nat.pos_of_dvd_of_pos hd hn
    grind
  calc
    third n = ∑ d ∈ n.divisors, moebius (n / d) * total third d := (invert third hn).symm
    _ = ∑ d ∈ n.divisors, if d ≤ 4 then moebius (n / d) else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [total_third (Nat.pos_of_mem_divisors hd)]
      split <;> simp
    _ = ∑ d ∈ s, if d ∣ n then moebius (n / d) else 0 := by
      rw [← sum_filter, hs, sum_filter]
    _ = _ := by
      simp [s]
      ring

theorem cancel_two {n : ℕ} (h : n % 4 = 2) :
    moebius n + moebius (n / 2) = 0 := by
  have hp : Odd (n / 2) := by exact ⟨n / 4, by omega⟩
  have he := isMultiplicative_moebius.map_mul_of_coprime hp.coprime_two_left
  rw [moebius_apply_prime Nat.prime_two, show 2 * (n / 2) = n by omega] at he
  rw [he]
  ring

theorem vanish {n : ℕ} (h : 4 ∣ n) : moebius n = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  exact fun hs => Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hs 2 h))

theorem identify {n : ℕ} (hn : 0 < n) : f n = third n := by
  rw [expand hn]
  unfold f
  by_cases h : n % 4 = 0
  · have h4 : 4 ∣ n := by omega
    have h2 : 2 ∣ n := by omega
    rw [if_pos h, if_pos h2, if_pos h4, vanish h4]
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3, vanish (n := n / 3) (by omega)]
      ring
    · rw [if_neg h3]
      ring
  rw [if_neg h, if_neg (by omega : ¬4 ∣ n)]
  by_cases he : 2 ∣ n
  · rw [if_pos he, cancel_two (by omega)]
    by_cases h3 : 3 ∣ n
    · simp [show n % 12 = 6 by omega, h3]
    · rw [if_pos (by omega : n % 12 = 2 ∨ n % 12 = 10), if_neg h3]
      simp
  rw [if_neg he, if_neg (by omega : ¬(n % 12 = 2 ∨ n % 12 = 10))]
  by_cases h3 : 3 ∣ n
  · rw [if_pos (by omega : n % 12 = 3 ∨ n % 12 = 9), if_pos h3]
    simp
  · rw [if_neg (by omega : ¬(n % 12 = 3 ∨ n % 12 = 9)), if_neg (by omega : n % 12 ≠ 6),
      if_neg h3]
    simp

end OMA.P_mo_210286_c2

open OMA.S_mo_210286_c2 OMA.P_mo_210286_c2

theorem OMA.solution : type_of% @OMA.S_mo_210286_c2.main := by
  intro n hn
  refine ⟨identify hn, ?_⟩
  rw [identify hn, ← stable hn]
  apply Finset.sum_congr rfl
  intro d hd
  exact identify (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1)
