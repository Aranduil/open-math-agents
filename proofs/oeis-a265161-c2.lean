import OMAStatements.S_oeis_a265161_c2
import Mathlib

namespace OMA.OEISA265161C2

open OMA.S_oeis_a265161_c2

open OMA.S_oeis_a265161_c2

abbrev P3 (m : ℕ) : Prop := 2 ∉ Nat.digits 3 m

theorem P3_zero : P3 0 := by
  show 2 ∉ Nat.digits 3 0
  rw [Nat.digits_zero]
  exact List.not_mem_nil

theorem P3_step (x : ℕ) (hx : 0 < x) : P3 x ↔ (x % 3 ≠ 2 ∧ P3 (x / 3)) := by
  show 2 ∉ Nat.digits 3 x ↔ (x % 3 ≠ 2 ∧ 2 ∉ Nat.digits 3 (x / 3))
  rw [Nat.digits_def' (by norm_num) hx, List.mem_cons, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, h2⟩

theorem P3_3m (m : ℕ) : P3 (3 * m) ↔ P3 m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    exact Iff.rfl
  · rw [P3_step (3 * m) (by omega)]
    have e1 : 3 * m % 3 = 0 := by omega
    have e2 : 3 * m / 3 = m := by omega
    rw [e1, e2]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩

theorem P3_3m1 (m : ℕ) : P3 (3 * m + 1) ↔ P3 m := by
  rw [P3_step (3 * m + 1) (by omega)]
  have e1 : (3 * m + 1) % 3 = 1 := by omega
  have e2 : (3 * m + 1) / 3 = m := by omega
  rw [e1, e2]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

theorem P3_3m2 (m : ℕ) : ¬ P3 (3 * m + 2) := by
  rw [P3_step (3 * m + 2) (by omega)]
  have e1 : (3 * m + 2) % 3 = 2 := by omega
  rw [e1]
  exact fun h => h.1 rfl

theorem count3 (m : ℕ) : Nat.count P3 (3 * m) = 2 * Nat.count P3 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by ring
    have h2 : ¬ P3 (3 * m + 1 + 1) := P3_3m2 m
    rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
    by_cases h : P3 m
    · rw [if_pos ((P3_3m m).2 h), if_pos ((P3_3m1 m).2 h), if_neg h2, if_pos h]
      omega
    · rw [if_neg (fun h' => h ((P3_3m m).1 h')), if_neg (fun h' => h ((P3_3m1 m).1 h')),
        if_neg h2, if_neg h]
      omega

theorem P3_pow (k : ℕ) : P3 (3 ^ k) := by
  induction k with
  | zero => exact (P3_3m1 0).2 P3_zero
  | succ k ih =>
    rw [pow_succ, mul_comm]
    exact (P3_3m _).2 ih

theorem P3_inf : (Set.ofPred P3).Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (by norm_num : 2 ≤ 3)) P3_pow

noncomputable def cc (j : ℕ) : ℕ := Nat.nth P3 j

theorem cc_even (j : ℕ) : cc (2 * j) = 3 * cc j := by
  have hP : P3 (cc j) := Nat.nth_mem_of_infinite P3_inf j
  have hc : Nat.count P3 (cc j) = j := Nat.count_nth_of_infinite P3_inf j
  have h := Nat.nth_count ((P3_3m _).2 hP)
  rw [count3, hc] at h
  exact h

theorem cc_odd (j : ℕ) : cc (2 * j + 1) = 3 * cc j + 1 := by
  have hP : P3 (cc j) := Nat.nth_mem_of_infinite P3_inf j
  have hc : Nat.count P3 (cc j) = j := Nat.count_nth_of_infinite P3_inf j
  have h := Nat.nth_count ((P3_3m1 _).2 hP)
  rw [Nat.count_succ, count3, hc, if_pos ((P3_3m _).2 hP)] at h
  exact h

theorem key (j t : ℕ) : 2 * cc (2 ^ t * (2 * j + 1) - 1) + 1 = 3 ^ t * (6 * cc j + 1) := by
  induction t with
  | zero =>
    have e : 2 ^ 0 * (2 * j + 1) - 1 = 2 * j := by simp
    rw [e, cc_even]
    ring
  | succ t ih =>
    have hq : 0 < 2 ^ t * (2 * j + 1) := by positivity
    have e0 : 2 ^ (t + 1) * (2 * j + 1) = 2 * (2 ^ t * (2 * j + 1)) := by ring
    have e : 2 ^ (t + 1) * (2 * j + 1) - 1 = 2 * (2 ^ t * (2 * j + 1) - 1) + 1 := by
      rw [e0]
      omega
    rw [e, cc_odd]
    calc 2 * (3 * cc (2 ^ t * (2 * j + 1) - 1) + 1) + 1
        = 3 * (2 * cc (2 ^ t * (2 * j + 1) - 1) + 1) := by ring
      _ = 3 * (3 ^ t * (6 * cc j + 1)) := by rw [ih]
      _ = 3 ^ (t + 1) * (6 * cc j + 1) := by ring

theorem In_of_P3 : ∀ c : ℕ, P3 c → InA191107 (3 * c + 1) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      exact InA191107.base
    · have hstep := (P3_step c h).1 hc
      have hq := ih (c / 3) (by omega) hstep.2
      have h3 := hstep.1
      rcases (by omega : c % 3 = 0 ∨ c % 3 = 1) with h0 | h1
      · have e : 3 * c + 1 = 3 * (3 * (c / 3) + 1) - 2 := by omega
        rw [e]
        exact InA191107.step1 hq
      · have e : 3 * c + 1 = 3 * (3 * (c / 3) + 1) + 1 := by omega
        rw [e]
        exact InA191107.step2 hq

theorem P3_of_In : ∀ x : ℕ, InA191107 x → ∃ c, P3 c ∧ x = 3 * c + 1 := by
  intro x hx
  induction hx with
  | base => exact ⟨0, P3_zero, rfl⟩
  | step1 _ ih =>
    obtain ⟨c, hc, rfl⟩ := ih
    exact ⟨3 * c, (P3_3m c).2 hc, by omega⟩
  | step2 _ ih =>
    obtain ⟨c, hc, rfl⟩ := ih
    exact ⟨3 * c + 1, (P3_3m1 c).2 hc, by omega⟩

theorem In_eq : (fun i => InA191107 (3 * i + 1)) = P3 := by
  funext i
  apply propext
  constructor
  · intro h
    obtain ⟨c, hc, e⟩ := P3_of_In _ h
    have e' : i = c := by omega
    rw [e']
    exact hc
  · exact In_of_P3 i

theorem In_inf : (Set.ofPred InA191107).Infinite := by
  have hinj : Function.Injective (fun k : ℕ => 3 * 3 ^ k + 1) := by
    intro a b hab
    have h1 : 3 * 3 ^ a + 1 = 3 * 3 ^ b + 1 := hab
    have h2 : 3 ^ a = 3 ^ b := by omega
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h2
  exact Set.infinite_of_injective_forall_mem hinj (fun k => In_of_P3 _ (P3_pow k))

theorem nth_In (j : ℕ) : Nat.nth InA191107 j = 3 * cc j + 1 := by
  have hf : StrictMono (fun c : ℕ => 3 * c + 1) := by
    intro a b hab
    show 3 * a + 1 < 3 * b + 1
    omega
  have h : 3 * Nat.nth (fun i => InA191107 (3 * i + 1)) j + 1 = Nat.nth InA191107 j :=
    Nat.nth_comp_of_strictMono (p := InA191107) (n := j) hf
      (fun k hk => by
        obtain ⟨c, _, e⟩ := P3_of_In k hk
        exact ⟨c, e.symm⟩)
      (fun hfi => absurd hfi In_inf)
  rw [In_eq] at h
  exact h.symm

theorem main' : 
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → (A n k : ℤ) = (A191107 n : ℤ) * 3 ^ (k + 1) - 1
    := by
  intro n hn k hk
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have hA9 : A265159 (j + 1) (t + 1) = 5 + 9 * cc (2 ^ t * (2 * j + 1) - 1) := by
    have e : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    show 5 + 9 * Nat.nth P3 (2 ^ (t + 1 - 1) * (2 * (j + 1) - 1) - 1) = _
    rw [Nat.add_sub_cancel, e]
    rfl
  have hB : A191107 (j + 1) = 3 * cc j + 1 := nth_In j
  have hkey := key j t
  obtain ⟨h, hh⟩ : ∃ h, 3 ^ (t + 1) = 2 * h + 1 := by
    have hm : 3 ^ (t + 1) % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    exact ⟨3 ^ (t + 1) / 2, by omega⟩
  have hA : A (j + 1) (t + 1) = 3 * h + (5 + 9 * cc (2 ^ t * (2 * j + 1) - 1)) := by
    show 3 * (3 ^ (t + 1) - 1) / 2 + A265159 (j + 1) (t + 1) = _
    rw [hA9, hh]
    omega
  rw [hA, hB]
  push_cast
  have hkZ : (2 : ℤ) * (cc (2 ^ t * (2 * j + 1) - 1) : ℤ) + 1
      = 3 ^ t * (6 * (cc j : ℤ) + 1) := by
    exact_mod_cast hkey
  have hhZ : (3 : ℤ) ^ (t + 1) = 2 * (h : ℤ) + 1 := by exact_mod_cast hh
  have h2 : (2 : ℤ) * (3 * (h : ℤ) + (5 + 9 * (cc (2 ^ t * (2 * j + 1) - 1) : ℤ)))
      = 2 * ((3 * (cc j : ℤ) + 1) * 3 ^ (t + 1 + 1) - 1) := by
    linear_combination 9 * hkZ - 3 * hhZ
  linarith

end OMA.OEISA265161C2

theorem OMA.solution : type_of% @OMA.S_oeis_a265161_c2.main := by
  exact OMA.OEISA265161C2.main'
