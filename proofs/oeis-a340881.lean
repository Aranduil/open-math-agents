import OMAStatements.S_oeis_a340881
import Mathlib

open OMA.S_oeis_a340881

private def tri (n : ℕ) : ℕ := n * (n + 1) / 2

private lemma t2 (n : ℕ) : 2 * tri n = n * (n + 1) := by
  have hm : n * (n + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    by_cases h : n % 2 = 0
    · simp [h]
    · simp [show (n + 1) % 2 = 0 by omega]
  unfold tri; have := Nat.mod_add_div (n * (n + 1)) 2; omega

private lemma crec (p n : ℕ) : (a (n + 1) : ZMod p) = (a n : ZMod p) * (2 ^ n - 1) + 2 ^ tri n := by
  have hr : a (n + 1) = a n * (2 ^ n - 1) + 2 ^ tri n := by
    unfold a; rw [Finset.sum_range_succ]; congr 1
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k hk => by rw [Finset.prod_Ico_succ_top (by have := Finset.mem_range.mp hk; omega)]; ring
    · simp [tri]
  have hp : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_two_pow
  push_cast [hr, Nat.cast_sub hp]; rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a340881.main := by
  intro p hp
  have hper : Function.Periodic (fun m : ℕ => a (m + 1) % p) (2 * (p - 1)) := by
    have h1 : a 1 = 1 := by norm_num [a]
    by_cases h2 : p = 2
    · subst p
      have hc (n : ℕ) : (a (n + 1) : ZMod 2) = 1 := by
        induction n with
        | zero => simp [h1]
        | succ n ih =>
          have ht : tri (n + 1) ≠ 0 := fun ht => by
            have := t2 (n + 1); rw [ht] at this
            have : 0 < (n + 1) * (n + 2) := by positivity
            linarith
          rw [crec, ih, show (2 : ZMod 2) = 0 by decide, zero_pow (Nat.succ_ne_zero _), zero_pow ht]; decide
      exact fun n => (ZMod.natCast_eq_natCast_iff' _ _ _).mp ((hc _).trans (hc _).symm)
    · let _ : Fact p.Prime := ⟨hp⟩
      have hnon : (2 : ZMod p) ≠ 0 := fun hz => h2 ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz) |>.resolve_left hp.ne_one)
      have hf : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hnon
      let t := 2 * (p - 1)
      have hpow (i j : ℕ) : (2 : ZMod p) ^ (i + (p - 1) * j) = 2 ^ i := by rw [pow_add, pow_mul, hf, one_pow, mul_one]
      have hA (n : ℕ) : (2 : ZMod p) ^ (n + t) = 2 ^ n := by simpa only [t, Nat.mul_comm 2 (p - 1)] using hpow n 2
      have hB (n : ℕ) : (2 : ZMod p) ^ tri (n + t) = 2 ^ tri n := by
        have ts : tri (n + 2 * (p - 1)) = tri n + (p - 1) * (2 * n + 2 * (p - 1) + 1) := by
          have : 2 * tri (n + 2 * (p - 1)) = 2 * (tri n + (p - 1) * (2 * n + 2 * (p - 1) + 1)) := by
            rw [t2, Nat.mul_add 2 (tri n), t2]; ring
          omega
        change (2 : ZMod p) ^ tri (n + 2 * (p - 1)) = _; rw [ts]; exact hpow _ _
      have hC (n : ℕ) : (a (n + t + 1) : ZMod p) = (a (n + 1) : ZMod p) := by
        induction n with
        | zero =>
          simp only [zero_add, h1, Nat.cast_one]
          rw [crec, show (2 : ZMod p) ^ t = 1 by simpa using hA 0, show (2 : ZMod p) ^ tri t = 1 by simpa [tri] using hB 0, sub_self, mul_zero, zero_add]
        | succ n ih => rw [crec, crec (n := n + 1), hA, hB, show n + 1 + t = n + t + 1 by omega, ih]
      exact fun n => (ZMod.natCast_eq_natCast_iff' _ _ _).mp (hC n)
  let f (m : ℕ) := a (m + 1) % p
  let sh (g : ℕ → ℕ) (m : ℕ) := g (m + 1)
  have hsh (t m : ℕ) : (sh^[t] f) m = f (m + t) := by
    induction t generalizing m with | zero => simp | succ t ih => rw [Function.iterate_succ_apply']; change (sh^[t] f) (m + 1) = _; rw [ih]; congr 1; omega
  have hiff (t : ℕ) : Function.IsPeriodicPt sh t f ↔ Function.Periodic f t :=
    ⟨fun h m => by rw [← hsh, h], fun h => funext fun m => by rw [hsh]; exact h m⟩
  have H := (hiff _).mpr hper
  exact ⟨Function.minimalPeriod sh f, H.minimalPeriod_pos (by have := hp.two_le; omega),
    (hiff _).mp (Function.isPeriodicPt_minimalPeriod sh f),
    fun U hU h => ((hiff U).mpr h).minimalPeriod_le hU, H.minimalPeriod_dvd⟩
