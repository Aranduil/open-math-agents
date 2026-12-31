import OMAStatements.S_oeis_a123120
import Mathlib

open OMA.S_oeis_a123120

theorem A {a b x y n m : ℕ} (h : IsSumPosSquares a x) (g : IsSumPosSquares b y) (hn : a + b = n)
    (hm : x + y = m) : IsSumPosSquares n m := by
  subst hn hm
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨g, hg, rfl⟩ := g
  exact ⟨Fin.append f g, fun i => i.addCases (by simp [hf]) (by simp [hg]), by simp [Fin.sum_univ_add]⟩

theorem Q {k : ℕ} (h : 0 < k) : IsSumPosSquares 1 (k ^ 2) := ⟨fun _ => k, fun _ => h, by simp⟩

def R : ℕ → ℕ → Bool
  | 0, m => m == 0
  | n + 1, m => (List.range m).any fun k => (k + 1) ^ 2 ≤ m && R n (m - (k + 1) ^ 2)

theorem hR : ∀ n m, R n m → IsSumPosSquares n m
  | 0, m, h => ⟨nofun, nofun, by simp_all [R]⟩
  | n + 1, m, h => by
    simp only [R, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, -, hk, h⟩ := h
    exact A (hR n _ h) (Q (by omega : 0 < k + 1)) rfl (by omega)

theorem P (k : ℕ) : ∃ j ≤ 1, IsSumPosSquares j (k ^ 2) := by
  rcases k.eq_zero_or_pos with rfl | h
  · exact ⟨0, by simp, hR 0 0 rfl⟩
  · exact ⟨1, le_rfl, Q h⟩

theorem F : ∀ n m, IsSumPosSquares n m → n ≤ m ∧ m ≠ n + 1 ∧ m ≠ n + 2 ∧ m ≠ n + 4 ∧
    m ≠ n + 5 ∧ m ≠ n + 7 ∧ m ≠ n + 10 ∧ m ≠ n + 13
  | 0, m, ⟨f, _, h⟩ => by simp at h; omega
  | n + 1, m, ⟨f, hf, h⟩ => by
    rw [Fin.sum_univ_succ] at h
    have := F n _ ⟨_, fun i => hf i.succ, rfl⟩
    rcases (by have := hf 0; omega : f 0 = 1 ∨ f 0 = 2 ∨ f 0 = 3 ∨ 4 ≤ f 0) with e | e | e | e
    any_goals simp [e] at h; omega
    have := Nat.pow_le_pow_left e 2
    norm_num at this
    omega

theorem S (m : ℕ) (h : 6 ≤ m) (h7 : m ≠ 7) (h8 : m ≠ 8) (h10 : m ≠ 10) (h11 : m ≠ 11) (h13 : m ≠ 13)
    (h16 : m ≠ 16) (h19 : m ≠ 19) : IsSumPosSquares 6 m := by
  by_cases hm : m < 26
  · exact hR 6 m (by interval_cases m <;> first | omega | decide)
  have T : ∀ s ≤ 4, R (6 - s) 26 := by decide
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m - 26)
  obtain ⟨i, hi, ha⟩ := P a
  obtain ⟨j, hj, hb⟩ := P b
  obtain ⟨k, hk, hc⟩ := P c
  obtain ⟨l, hl, hd⟩ := P d
  exact A (A (A (A ha hb rfl rfl) hc rfl rfl) hd rfl rfl)
    (hR _ 26 (T (i + j + k + l) (by omega))) (by omega) (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a123120.main := fun n hn m _ =>
  ⟨F n m, fun h => A (⟨fun _ => 1, by simp, by simp⟩ : IsSumPosSquares (n - 6) (n - 6)) (S (m - n + 6) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)⟩
