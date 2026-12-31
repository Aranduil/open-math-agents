import OMAStatements.S_oeis_a201044
import Mathlib

open OMA.S_oeis_a201044 PowerSeries Finset Matrix

def B (F : ℕ → ℕ → ℤ) (x t : ℕ) := ∑ i ∈ range t, F (i + 1) (x + t - i - 1)

def g (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, x => g n k 0 + ∑ i ∈ range n, g n k (i + 1) + ∑ i ∈ range (n - x), g n k (i + 1)

def D : ℕ → (ℕ → ℕ → ℤ) → Prop
  | 0, F => ∀ x t, F x t = 0
  | d + 1, F => D d (fun x t => F (x + 1) t - F x t) ∧ D d fun x t => F x (t + 1) - F x t

theorem D1 : ∀ {d F G}, D d F → D d G → D d fun x t => F x t + G x t
  | 0, F, G, h, g => by simp_all [D]
  | d + 1, F, G, h, g => by simpa only [D, add_sub_add_comm] using ⟨D1 h.1 g.1, D1 h.2 g.2⟩

theorem D2 : ∀ {d F}, D d F → D d fun x t => F (t + 1) x
  | 0, F, h => fun x t => h _ _
  | d + 1, F, h => ⟨D2 h.2, D2 h.1⟩

theorem D3 : ∀ {d F}, D d F → D (d + 1) F
  | 0, F, h => by simp_all [D]
  | d + 1, F, h => ⟨D3 h.1, D3 h.2⟩

theorem D4 : ∀ {d F}, D d F → D d fun x t => F 0 (x + t)
  | 0, F, h => fun x t => h _ _
  | d + 1, F, h => ⟨by simpa only [add_right_comm] using D4 h.2, D4 h.2⟩

theorem D5 : ∀ {d F}, D d F → D (d + 1) (B F)
  | 0, F, h => by simp_all [D, B]
  | d + 1, F, h => by
    have e x t : B F (x + 1) t - B F x t = B (fun x t => F x (t + 1) - F x t) x t := by
      simp only [B, ← sum_sub_distrib]
      congr! 3
      grind
    refine ⟨by simpa only [e] using D5 h.2, ?_⟩
    have g x t : B F x (t + 1) - B F x t = F (t + 1) x + B (fun x t => F x (t + 1) - F x t) x t := by
      rw [← e, B, sum_range_succ, B, B]
      grind
    simpa only [g] using D1 (D2 h) (D5 h.2)

theorem E : ∀ k, D (k + 1) fun x t => g (x + t) k x
  | 0 => by simp [D, g]
  | k + 1 => by
    have h := E k
    convert D1 (D1 (D3 (D4 h)) (D4 (D5 h))) (D5 h) using 3 with x t
    simp only [g, B, Nat.add_sub_cancel_left, zero_add]
    push_cast
    congr! 3
    all_goals grind

theorem G : ∀ {d F}, D d F → ∀ n, (fwdDiff 1)^[d] (F 0) n = 0
  | 0, F, h => h 0
  | d + 1, F, h => (G h.2 :)

theorem L (g : ℕ → ℕ) (a : ℕ) : ∀ b : ℕ, ∑ s ∈ Icc (-a : ℤ) b, g s.natAbs = g 0 + ∑ i ∈ range a, g (i + 1) + ∑ i ∈ range b, g (i + 1)
  | 0 => by
    induction a with
    | zero => simp
    | succ a h =>
      rw [show Icc (-(a + 1 : ℕ) : ℤ) (0 : ℕ) = insert (-(a + 1 : ℕ) : ℤ) (Icc (-a : ℤ) (0 : ℕ)) by grind, sum_insert (by simp), h, sum_range_succ]
      grind
  | b + 1 => by
    rw [show Icc (-a : ℤ) (b + 1 : ℕ) = insert ((b + 1 : ℕ) : ℤ) (Icc (-a : ℤ) b) by grind, sum_insert (by simp), L, sum_range_succ]
    grind

theorem K {n : ℕ} : ∀ k (y : ℤ), y.natAbs ≤ n → #{x ∈ Fintype.piFinset fun _ : Fin k => Icc (-n : ℤ) n | ∀ i, |x i - (vecCons y x : Fin (k + 1) → ℤ) i.castSucc| ≤ n} = g n k y.natAbs
  | 0, y, h => by simp [g]
  | k + 1, y, h => by
    have e := filter_piFinset_eq_map_consEquiv (fun _ : Fin (k + 1) => Icc (-n : ℤ) n) fun _ => True
    rw [filter_true] at e
    rw [card_filter, e, sum_map, sum_product]
    trans ∑ s ∈ Icc (-n : ℤ) n with |s - y| ≤ n, g n k s.natAbs
    · rw [sum_filter]
      refine sum_congr rfl fun s hs => ?_
      rw [← K k s (by grind), card_filter]
      simp [Fin.consEquiv, Fin.forall_fin_succ (n := k), ← vecCons.eq_1, ite_and]
      rfl
    · rw [g]
      obtain h | h := le_total 0 y
      · rw [add_right_comm, ← L]
        congr
        ext
        grind
      · rw [← L]
        congr
        ext
        grind

theorem A n : a n = g n 5 0 := by
  refine .trans ?_ (K 5 0 (by simp))
  rw [a]
  congr 1
  refine filter_congr fun x h => ?_
  have := Fintype.mem_piFinset.1 h 0
  simp [Fin.forall_fin_succ, abs_le] at *
  grind

theorem v : a 1 = 99 ∧ a 2 = 1161 ∧ a 3 = 6083 ∧ a 4 = 21141 ∧ a 5 = 57343 ∧ a 6 = 131781 := by
  simp only [A]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a201044.main := by
  have b n := G (E 5) (n + 1)
  simp only [fwdDiff_iter_eq_sum_shift, zero_add, ← A, sum_range_succ] at b
  norm_num [Nat.choose] at b
  have v := v
  generalize @a = a at *
  constructor
  · have q n := congrArg (Int.cast (R := ℚ)) (b n)
    push_cast at q
    rw [eq_mul_inv_iff_mul_eq (by simp)]
    ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [v, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_ratCast, ← map_ofNat C] <;> grind
  · intro n h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    grind
