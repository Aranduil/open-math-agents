import OMAStatements.S_oeis_a073602
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a073602_R1
open Finset OMA.S_oeis_a073602
open scoped Classical
noncomputable section

-- The forcing observation is also in tygyh's board note. These weights use
-- the congruence alone, even for previously used primes (cf. MBimrose's correction).
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ B : ℕ, ∀ N ≥ B,
  ∑ m ∈ Ioc p N, (1 / (((((∑ k ∈ range m, a k) + p) % Nat.nth Nat.Prime m : ℕ) : ℝ) + 1)^2 : ℝ) ≤ 2 * (∑ m ∈ Ioc p N, 1 / (Nat.nth Nat.Prime m : ℝ))
def H2 : Prop := ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ N ≥ B,
  (∑ m ∈ Ioc p N, 1 / (Nat.nth Nat.Prime m : ℝ)) < 2 * ∑ m ∈ Ioc p N, ((1 / (((((∑ k ∈ range m, a k) + p) % Nat.nth Nat.Prime m : ℕ) : ℝ) + 1)^2 : ℝ))^2

theorem unfoldChoice (m : ℕ) :
    a m = sInf {t : ℕ | t.Prime ∧ (∀ k < m, t ≠ a k) ∧ Nat.nth Nat.Prime m ∣ (∑ k ∈ range m, a k) + t} := by
  have hs : (∑ k ∈ range m, if k < m then a k else 0) = ∑ k ∈ range m, a k := by
    exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  rw [← hs]
  conv =>
    lhs
    unfold a
    rw [Nat.strongRecOn_eq]
  rfl

theorem forced (p m : ℕ) (pr : p.Prime) (lt : p < m)
    (dvd : Nat.nth Nat.Prime m ∣ (∑ k ∈ range m, a k) + p) : ∃ n : ℕ, a n = p := by
  by_contra! miss
  let S := {t : ℕ | t.Prime ∧ (∀ k < m, t ≠ a k) ∧ Nat.nth Nat.Prime m ∣ (∑ k ∈ range m, a k) + t}
  have hp : p ∈ S := ⟨pr,fun k _ => (miss k).symm,dvd⟩
  have least : IsLeast S (a m) := by
    rw [unfoldChoice]
    exact ⟨Nat.sInf_mem ⟨p,hp⟩, fun t ht => Nat.sInf_le ht⟩
  have sm := lt_of_le_of_ne (least.2 hp) (miss m)
  have dm : Nat.nth Nat.Prime m ∣ (∑ k ∈ range m, a k) + a m := least.1.2.2
  have diff : Nat.nth Nat.Prime m ∣ p - a m := by
    rw [show p - a m = ((∑ k ∈ range m, a k) + p) - ((∑ k ∈ range m, a k) + a m) by omega]
    exact Nat.dvd_sub dvd dm
  have lower : m ≤ Nat.nth Nat.Prime m := Nat.le_nth fun h => (Nat.infinite_setOfPred_prime h).elim
  have := Nat.le_of_dvd (by omega) diff
  omega

theorem small (p m : ℕ) (h : ¬ Nat.nth Nat.Prime m ∣ (∑ k ∈ range m, a k) + p) : 4 * ((1 / (((((∑ k ∈ range m, a k) + p) % Nat.nth Nat.Prime m : ℕ) : ℝ) + 1)^2 : ℝ))^2 ≤ (1 / (((((∑ k ∈ range m, a k) + p) % Nat.nth Nat.Prime m : ℕ) : ℝ) + 1)^2 : ℝ) := by
  have pos : 1 ≤ ((∑ k ∈ range m, a k) + p) % Nat.nth Nat.Prime m := by
    have hh := mt Nat.dvd_of_mod_eq_zero h
    omega
  have real : 1 ≤ ((((∑ k ∈ range m, a k) + p) % Nat.nth Nat.Prime m : ℕ) : ℝ) := by exact_mod_cast pos
  have top : (1 / (((((∑ k ∈ range m, a k) + p) % Nat.nth Nat.Prime m : ℕ) : ℝ) + 1)^2 : ℝ) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have bot : 0 ≤ (1 / (((((∑ k ∈ range m, a k) + p) % Nat.nth Nat.Prime m : ℕ) : ℝ) + 1)^2 : ℝ) := by positivity
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073602.main := by
  intro upper lower p pr
  obtain ⟨B,ub⟩ := upper p pr
  obtain ⟨N,hN,h⟩ := lower p pr B
  by_contra miss
  have hs : 4 * ∑ m ∈ Ioc p N, ((1 / (((((∑ k ∈ range m, a k) + p) % Nat.nth Nat.Prime m : ℕ) : ℝ) + 1)^2 : ℝ))^2 ≤ ∑ m ∈ Ioc p N, (1 / (((((∑ k ∈ range m, a k) + p) % Nat.nth Nat.Prime m : ℕ) : ℝ) + 1)^2 : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    exact small p m fun dv => miss (forced p m pr (mem_Ioc.mp hm).1 dv)
  linarith [ub N hN]

end
end OMA.R_oeis_a073602_R1
