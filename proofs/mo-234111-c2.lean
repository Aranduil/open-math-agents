import OMAStatements.S_mo_234111_c2

open OMA.S_mo_234111_c2

namespace OMA.Mo234111c2

private def R (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => p 0
  | 1 => p 1 - 2 * p 0
  | k + 2 => p k.succ.succ - 2 * p k.succ + p k

private def T (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => p 1
  | 1 => 2 * p 2 - p 1 + p 0
  | k + 2 => ((k : ℤ) + 3) * p k.succ.succ.succ -
      ((k : ℤ) + 2) * p k.succ.succ + p k.succ

private theorem R_row (p : ℕ → ℤ) : R (row p) = T p := by
  funext k
  rcases k with _ | _ | k
  · rfl
  · simp only [R, T, row]
    ring
  · simp only [R, T]
    rw [row]
    ring

private theorem R_inj {p q : ℕ → ℤ} (h : R p = R q) : p = q := by
  suffices hp : ∀ k : ℕ, p k = q k ∧ p k.succ = q k.succ from
    funext fun k => (hp k).1
  intro k
  induction k with
  | zero =>
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [R] at h0 h1
    exact ⟨h0, by linarith⟩
  | succ k ih =>
    have hk := congrFun h k.succ.succ
    simp only [R] at hk
    obtain ⟨h0, h1⟩ := ih
    exact ⟨h1, by linarith⟩

private theorem row_linear (c : ℤ) (p q : ℕ → ℤ) :
    row (fun k => c * p k + q k) = fun k => c * row p k + row q k := by
  apply R_inj
  rw [R_row]
  have hp := congrFun (R_row p)
  have hq := congrFun (R_row q)
  funext k
  rcases k with _ | _ | k <;>
    simp only [R, T] at hp hq ⊢
  · specialize hp 0
    specialize hq 0
    simp only [R, T] at hp hq
    rw [hp, hq]
  · specialize hp 1
    specialize hq 1
    simp only [R, T] at hp hq
    linear_combination -c * hp - hq
  · specialize hp k.succ.succ
    specialize hq k.succ.succ
    simp only [R, T] at hp hq
    linear_combination -c * hp - hq

private theorem commute (p : ℕ → ℤ) :
    R (row p) = fun k => row (R p) k + 2 * p k := by
  apply R_inj
  rw [R_row]
  funext k
  have hp := congrFun (R_row (R p)) k
  rcases k with _ | _ | _ | _ | k <;>
    simp only [R, T, Nat.cast_succ] at hp ⊢ <;>
    linear_combination -hp

private theorem first_row : a 1 = fun k : ℕ => (k : ℤ) := by
  apply R_inj
  change R (row (a 0)) = _
  rw [R_row]
  funext k
  rcases k with _ | _ | k <;> norm_num [R, T, a, Nat.cast_succ] <;> ring

private theorem recurrence (m : ℕ) :
    R (a (m + 2)) = fun k => (2 * (m : ℤ) + 3) * a (m + 1) k + a m k := by
  induction m with
  | zero =>
    change R (row (a 1)) = _
    rw [R_row, first_row]
    funext k
    rcases k with _ | _ | k <;> norm_num [T, a, Nat.cast_succ] <;> ring
  | succ m ih =>
    change R (row (a (m + 2))) = _
    rw [commute, ih, row_linear]
    funext k
    change (2 * (m : ℤ) + 3) * a (m + 2) k + a (m + 1) k + 2 * a (m + 2) k =
      (2 * (m.succ : ℤ) + 3) * a (m + 2) k + a (m + 1) k
    push_cast
    ring

theorem result : type_of% @OMA.S_mo_234111_c2.main := by
  refine ⟨rfl, rfl, ?_⟩
  intro m
  have h := congrFun (recurrence m) 0
  simp only [R] at h
  convert h using 2 <;> ring

end OMA.Mo234111c2

theorem OMA.solution : type_of% @OMA.S_mo_234111_c2.main :=
  OMA.Mo234111c2.result
