import OMAStatements.S_oeis_a235282
import Mathlib

-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/e0ba6922014196202f58f7f8b05cafd38a0bac85/proofs/oeis-a235282.lean

-- Proof of the conjectures in OEIS A235282 (statement by @ivillar).
-- Idea: the subblock condition involves only consecutive rows, so the count is a walk count on rows
-- (transfer matrix). Checking the 16 x 16 row pairs:
-- * constant rows have no successor;
-- * rows with entries differing by 2 are followed by 2 such rows;
-- * rows differing by 1 are followed by 1 row differing by 3;
-- * rows differing by 3 are followed by 3 rows differing by 1.
-- Hence for n ≥ 1, a(n) = 4*2^n + 2h(n) + 6k(n) with h' = 3k and k' = h, so a(2j+1) = 2^(2j+3) + 12*3^j
-- and a(2j) = 2^(2j+2) + 8*3^j. This gives the recurrence (char. polynomial (t-2)(t^2-3)), the g.f. and
-- the closed form (the half-integer power of 3 for even n combines with sqrt(3)).

namespace OMAA235282Helpers

open OMA.S_oeis_a235282

instance (u v : Fin 2 → Fin 4) : Decidable (BlockOK u v) := by unfold BlockOK; infer_instance

abbrev R := Fin 2 → Fin 4

open Finset

abbrev Walk {n : ℕ} (x : Fin (n + 1) → R) : Prop :=
  ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)

lemma walk_cons (n : ℕ) (r : R) (y : Fin (n + 1) → R) :
    Walk (Fin.cons r y : Fin (n + 2) → R) ↔ BlockOK r (y 0) ∧ Walk y := by
  simp only [Walk, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero,
    ← Fin.succ_castSucc]

def F (n : ℕ) (s : R) : ℕ :=
  ∑ y : Fin n → R, if Walk (Fin.cons s y : Fin (n+1) → R) then 1 else 0

lemma F_zero (s : R) : F 0 s = 1 := by simp [F,Walk]

lemma F_succ (n : ℕ) (s : R) :
    F (n + 1) s = ∑ t : R, if BlockOK s t then F n t else 0 := by
  unfold F
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : BlockOK s t <;> simp [Fin.consEquiv,walk_cons,h]

def f : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0
where
  g : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * g n
  h : ℕ → ℕ
  | 0 => 1
  | n + 1 => 3 * k n
  k : ℕ → ℕ
  | 0 => 1
  | n + 1 => h n

abbrev Z (t : R) : Prop := t 0 = t 1
abbrev P2 (t : R) : Prop := (t 0 : ℕ) + 2 = t 1 ∨ (t 1 : ℕ) + 2 = t 0
abbrev P3 (t : R) : Prop := (t 0 : ℕ) + 3 = t 1 ∨ (t 1 : ℕ) + 3 = t 0

def V (n : ℕ) (s : R) : ℕ :=
  if Z s then f n else if P2 s then f.g n else if P3 s then f.h n else f.k n

lemma cZ : ∀ s : R, (univ.filter (fun t : R => BlockOK s t ∧ Z t)).card = 0 := by
  decide

lemma c2 : ∀ s : R, (univ.filter (fun t : R => BlockOK s t ∧ ¬ Z t ∧ P2 t)).card =
    if Z s then 0 else if P2 s then 2 else 0 := by decide

lemma c3 : ∀ s : R,
    (univ.filter (fun t : R => BlockOK s t ∧ ¬ Z t ∧ ¬ P2 t ∧ P3 t)).card =
    if Z s then 0 else if P2 s then 0 else if P3 s then 0 else 1 := by decide

lemma c1 : ∀ s : R,
    (univ.filter (fun t : R => BlockOK s t ∧ ¬ Z t ∧ ¬ P2 t ∧ ¬ P3 t)).card =
    if Z s then 0 else if P2 s then 0 else if P3 s then 3 else 0 := by decide

lemma tZ : (univ.filter (fun t : R => True ∧ Z t)).card = 4 := by decide
lemma t2 : (univ.filter (fun t : R => True ∧ ¬ Z t ∧ P2 t)).card = 4 := by decide
lemma t3 : (univ.filter (fun t : R => True ∧ ¬ Z t ∧ ¬ P2 t ∧ P3 t)).card = 2 := by decide
lemma t1 : (univ.filter (fun t : R => True ∧ ¬ Z t ∧ ¬ P2 t ∧ ¬ P3 t)).card = 6 := by decide

lemma split_V (n : ℕ) (P : Prop) [Decidable P] (t : R) :
    (if P then V n t else 0) = (((if P ∧ Z t then f n else 0) +
      (if P ∧ ¬ Z t ∧ P2 t then f.g n else 0)) + (if P ∧ ¬ Z t ∧ ¬ P2 t ∧ P3 t then f.h n else 0)) +
      (if P ∧ ¬ Z t ∧ ¬ P2 t ∧ ¬ P3 t then f.k n else 0) := by
  unfold V
  grind

lemma sum_V (n : ℕ) (P : R → Prop) [DecidablePred P] :
    (∑ t : R, if P t then V n t else 0) =
      (univ.filter (fun t => P t ∧ Z t)).card * f n +
      (univ.filter (fun t => P t ∧ ¬ Z t ∧ P2 t)).card * f.g n +
      (univ.filter (fun t => P t ∧ ¬ Z t ∧ ¬ P2 t ∧ P3 t)).card * f.h n +
      (univ.filter (fun t => P t ∧ ¬ Z t ∧ ¬ P2 t ∧ ¬ P3 t)).card * f.k n := by
  rw [sum_congr rfl (fun t _ => split_V n (P t) t), sum_add_distrib,
    sum_add_distrib, sum_add_distrib, sum_ite, sum_ite, sum_ite,
    sum_ite]
  simp only [sum_const, smul_eq_mul, add_zero, mul_zero]

lemma F_eq (n : ℕ) : ∀ s : R, F n s = V n s := by
  induction n with
  | zero =>
    intro s
    rw [F_zero]
    unfold V
    split_ifs <;> rfl
  | succ n ih =>
    intro s
    rw [F_succ]
    simp only [ih]
    rw [sum_V n (fun t => BlockOK s t), cZ s, c2 s, c3 s, c1 s]
    unfold V
    split_ifs <;> simp [f, f.g, f.h, f.k]

lemma a_eq (n : ℕ) : a n = 4 * f n + 4 * f.g n + 2 * f.h n + 6 * f.k n := by
  rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter,
      ← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
  change (∑ s : R, F n s) = _
  simp only [F_eq]
  simpa only [ite_true,tZ,t2,t3,t1] using sum_V n (fun _ => True)

lemma a_rec (n : ℕ) : a (n + 4) + 6 * a (n + 1) = 2 * a (n + 3) + 3 * a (n + 2) := by
  rw [a_eq, a_eq, a_eq, a_eq]
  simp only [f, f.g, f.h, f.k]
  ring

lemma a1 : a 1 = 20 := by rw [a_eq]; simp [f, f.g, f.h, f.k]
lemma a2 : a 2 = 40 := by rw [a_eq]; simp [f, f.g, f.h, f.k]
lemma a3 : a 3 = 68 := by rw [a_eq]; simp [f, f.g, f.h, f.k]

lemma g_pow (n : ℕ) : f.g n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [f.g, ih]; ring

lemma hk_closed (j : ℕ) : f.h (2 * j) = 3 ^ j ∧ f.k (2 * j) = 3 ^ j ∧
    f.h (2 * j + 1) = 3 ^ (j + 1) ∧ f.k (2 * j + 1) = 3 ^ j := by
  induction j with
  | zero => simp [f.h, f.k]
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e1 : f.h (2 * (j + 1)) = 3 * f.k (2 * j + 1) := by rfl
    have e2 : f.k (2 * (j + 1)) = f.h (2 * j + 1) := by rfl
    have e3 : f.h (2 * (j + 1) + 1) = 3 * f.k (2 * (j + 1)) := by simp only [f.h]
    have e4 : f.k (2 * (j + 1) + 1) = f.h (2 * (j + 1)) := by simp only [f.k]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1, h4]; ring
    · rw [e2, h3]
    · rw [e3, e2, h3]; ring
    · rw [e4, e1, h4]; ring

end OMAA235282Helpers

open OMA.S_oeis_a235282 OMAA235282Helpers PowerSeries Real

theorem OMA.solution : type_of% @OMA.S_oeis_a235282.main := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := a_rec k
    have h' : ((a (k + 4) : ℕ) : ℤ) + 6 * a (k + 1) = 2 * a (k + 3) + 3 * a (k + 2) := by
      exact_mod_cast h
    simp
    linarith
  · rw [G, eq_mul_inv_iff_mul_eq (by simp)]
    set F' := mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
    have e1 : F' * ((1 - 2 * X) * (1 - 3 * X ^ 2)) =
        F' - C (2 : ℚ) * (X ^ 1 * F') -
          C (3 : ℚ) * (X ^ 2 * F') +
          C (6 : ℚ) * (X ^ 3 * F') := by
      simp only [map_ofNat]
      ring
    have e2 : (4 * X * (5 - 18 * X ^ 2) : PowerSeries ℚ) =
        C (20 : ℚ) * X ^ 1 - C (72 : ℚ) * X ^ 3 := by
      simp only [map_ofNat]
      ring
    rw [e1, e2]
    ext n
    simp only [F', map_sub, map_add, coeff_C_mul, coeff_mk,
      coeff_X_pow_mul', coeff_X_pow]
    by_cases hn : n ≤ 3
    · interval_cases n <;> norm_num [a1, a2, a3]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
      have h := a_rec j
      have q : ((a (j + 4) : ℕ) : ℚ) + 6 * a (j + 1) = 2 * a (j + 3) + 3 * a (j + 2) := by
        exact_mod_cast h
      simp
      linear_combination q
  · have h3p : (0 : ℝ) < 3 := by norm_num
    have hs : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hn2 : n = 2 * (m + 1) := by omega
      subst hn2
      have hf : f (2 * (m + 1)) = 0 := rfl
      rw [a_eq, hf, (hk_closed (m + 1)).1, (hk_closed (m + 1)).2.1, g_pow]
      have er : (3 : ℝ) ^ (((-1 : ℝ) + ((2 * (m + 1) : ℕ) : ℝ)) / 2) = 3 ^ m * √3 := by
        rw [show ((-1 : ℝ) + ((2 * (m + 1) : ℕ) : ℝ)) / 2 = (m : ℝ) + 1 / 2 by push_cast; ring,
          rpow_add h3p, rpow_natCast, sqrt_eq_rpow]
      rw [er, show ((-1 : ℝ)) ^ (2 * (m + 1)) = 1 by rw [pow_mul]; norm_num]
      push_cast
      rw [show (2 : ℝ) ^ (2 + 2 * (m + 1)) = 4 * 2 ^ (2 * (m + 1)) by rw [pow_add]; norm_num]
      grind
    · subst hk
      have hf : f (2 * k + 1) = 0 := rfl
      rw [a_eq, hf, (hk_closed k).2.2.1, (hk_closed k).2.2.2, g_pow]
      have er : (3 : ℝ) ^ (((-1 : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2) = 3 ^ k := by simp
      rw [er, show ((-1 : ℝ)) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
      push_cast
      rw [show (2 : ℝ) ^ (2 + (2 * k + 1)) = 4 * 2 ^ (2 * k + 1) by rw [pow_add]; norm_num]
      ring
