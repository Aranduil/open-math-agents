import OMAStatements.S_mo_351457
import Mathlib

open OMA.S_mo_351457

namespace OMA.P_mo_351457

/-- Partial sums `∑_{k=1}^{m} n mod k` by structural recursion. -/
def Saux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Saux n k + n % (k + 1)

theorem Saux_eq (n : ℕ) : ∀ m, Saux n m = ∑ k ∈ Finset.Icc 1 m, n % k
  | 0 => by simp [Saux]
  | m + 1 => by
    rw [Saux, Saux_eq n m, Finset.sum_Icc_succ_top (by omega)]

theorem S_eq (n : ℕ) : S n = Saux n n := (Saux_eq n n).symm

/-- A prime at most `43` that divides `p` and differs from it. -/
def smallFactor (p : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].any (fun q => p % q == 0 && p != q)

def check (p : ℕ) : Bool :=
  smallFactor p || [0, 1, 2, 11, 17, 2161].contains p || Nat.gcd p (Saux p p) == 1

set_option maxRecDepth 100000 in
theorem check_all : ∀ p < 2162, check p = true := by
  decide +kernel

theorem small_not_prime (p : ℕ) (h : smallFactor p = true) : ¬ p.Prime := by
  intro hp
  unfold smallFactor at h
  rw [List.any_eq_true] at h
  obtain ⟨q, hq, hpq⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hpq
  have hq2 : 2 ≤ q := by simp at hq; omega
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hpq.1) with h | h
  · omega
  · exact hpq.2 h.symm

end OMA.P_mo_351457

open OMA.P_mo_351457 in
theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp
  have hc := check_all p (by omega)
  simp only [check, Bool.or_eq_true] at hc
  constructor
  · rintro ⟨hpr, hg⟩
    rcases hc with (h | h) | h
    · exact absurd hpr (small_not_prime p h)
    · simp at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hpr Nat.not_prime_zero
      · exact absurd hpr Nat.not_prime_one
      all_goals simp
    · rw [beq_iff_eq] at h
      rw [S_eq] at hg
      omega
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by rw [S_eq]; decide +kernel⟩
    · exact ⟨by norm_num, by rw [S_eq]; decide +kernel⟩
    · exact ⟨by norm_num, by rw [S_eq]; decide +kernel⟩
    · exact ⟨by norm_num, by rw [S_eq]; decide +kernel⟩
