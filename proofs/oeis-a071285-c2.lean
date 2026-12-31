import OMAStatements.S_oeis_a071285_c2
import Mathlib.Tactic

namespace OMA.P_oeis_a071285_c2

open OMA.S_oeis_a071285_c2

private def IsQuasiLinear (f : ℕ → Symbol) (P : ℕ) : Prop :=
  ∀ i : ℕ,
    (∃ a d δ : ℕ, ∀ k : ℕ, f (i + k * P) = Symbol.frac (a + k * δ) d) ∨
    (∀ k : ℕ, f (i + k * P) = Symbol.sep)

private lemma expandStream_quasiLinear (n : ℕ) (hn : 1 ≤ n) (old : ℕ → Symbol)
    (hold : IsQuasiLinear old (n * (n + 1))) :
    IsQuasiLinear (expandStream n old) ((n + 1) * (n + 2)) := by
  intro i
  set P1 := n * (n + 1) with hP1
  set P2 := (n + 1) * (n + 2) with hP2
  have hP1_even : P1 % 2 = 0 := by
    rw [hP1]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Nat.mod_eq_zero_of_dvd ⟨m * (m + m + 1), by ring⟩
    · exact Nat.mod_eq_zero_of_dvd ⟨(2 * m + 1) * (m + 1), by ring⟩
  have hq : ∀ k : ℕ, (i + k * P2) / (n + 2) = i / (n + 2) + k * (n + 1) := by
    intro k
    have : i + k * P2 = i + k * (n + 1) * (n + 2) := by rw [hP2]; ring
    rw [this, Nat.add_mul_div_right _ _ (by omega)]
  have hr : ∀ k : ℕ, (i + k * P2) % (n + 2) = i % (n + 2) := by
    intro k
    have : i + k * P2 = i + k * (n + 1) * (n + 2) := by rw [hP2]; ring
    rw [this, Nat.add_mul_mod_self_right]
  have hj : ∀ k : ℕ, (i / (n + 2) + k * (n + 1) + 1) * n =
      (i / (n + 2) + 1) * n + k * P1 := by
    intro k; rw [hP1]; ring
  have hjmod : ∀ k : ℕ, ((i / (n + 2) + 1) * n + k * P1) % 2 =
      ((i / (n + 2) + 1) * n) % 2 := by
    intro k
    rw [Nat.add_mod, Nat.mul_mod k P1, hP1_even, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
  have hjpos : 1 ≤ (i / (n + 2) + 1) * n := Nat.mul_pos (Nat.succ_pos _) (by omega)
  set q0 := i / (n + 2)
  set r0 := i % (n + 2)
  set j0 := (q0 + 1) * n
  by_cases h1 : r0 + 1 < n
  · have hstep := hold (q0 * n + r0)
    have heq : ∀ k : ℕ, expandStream n old (i + k * P2) = old (q0 * n + r0 + k * P1) := by
      intro k
      unfold expandStream
      simp only [hq k, hr k, h1, ↓reduceIte]
      congr 1; rw [hP1]; ring
    rcases hstep with ⟨a, d, δ, h⟩ | h
    · left; exact ⟨a, d, δ, fun k => by rw [heq k, h k]⟩
    · right; exact fun k => by rw [heq k, h k]
  · by_cases h2 : r0 + 1 = n
    · by_cases hodd : j0 % 2 = 1
      · left; refine ⟨q0, n + 1, n + 1, fun k => ?_⟩
        unfold expandStream
        simp only [hq k, hr k, h2, hj k, hjmod k, hodd, ↓reduceIte, lt_self_iff_false]
      · have hstep := hold (j0 - 1)
        have heq : ∀ k : ℕ, expandStream n old (i + k * P2) = old (j0 - 1 + k * P1) := by
          intro k
          unfold expandStream
          simp only [hq k, hr k, h2, hj k, hjmod k, hodd, ↓reduceIte, lt_self_iff_false]
          congr 1; exact Nat.sub_add_comm hjpos
        rcases hstep with ⟨a, d, δ, h⟩ | h
        · left; exact ⟨a, d, δ, fun k => by rw [heq k, h k]⟩
        · right; exact fun k => by rw [heq k, h k]
    · by_cases h3 : r0 = n
      · by_cases hodd : j0 % 2 = 1
        · right; intro k
          unfold expandStream
          simp only [hq k, hr k, h3, hj k, hjmod k, hodd, show ¬ n + 1 < n by omega, show ¬ n + 1 = n by omega, ↓reduceIte]
        · left; refine ⟨q0, n + 1, n + 1, fun k => ?_⟩
          unfold expandStream
          simp only [hq k, hr k, h3, hj k, hjmod k, hodd, show ¬ n + 1 < n by omega, show ¬ n + 1 = n by omega, ↓reduceIte]
      · have hstep := hold (j0 - 1)
        have heq : ∀ k : ℕ, expandStream n old (i + k * P2) = old (j0 - 1 + k * P1) := by
          intro k
          unfold expandStream
          simp only [hq k, hr k, h1, h2, h3, hj k, ↓reduceIte]
          congr 1; exact Nat.sub_add_comm hjpos
        rcases hstep with ⟨a, d, δ, h⟩ | h
        · left; exact ⟨a, d, δ, fun k => by rw [heq k, h k]⟩
        · right; exact fun k => by rw [heq k, h k]

private lemma peirce_quasiLinear (n : ℕ) (hn : 1 ≤ n) :
    IsQuasiLinear (peirce n) (n * (n + 1)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro i
      by_cases he : i % 2 = 0
      · left; refine ⟨i / 2, 1, 1, fun k => ?_⟩
        simp only [OMA.S_oeis_a071285_c2.peirce, show 1 * (1 + 1) = 2 by decide]
        have hm : (i + k * 2) % 2 = 0 := by omega
        have hd : (i + k * 2) / 2 = i / 2 + k := by omega
        simp [he, hd]
      · right; intro k
        simp only [OMA.S_oeis_a071285_c2.peirce, show 1 * (1 + 1) = 2 by decide]
        have hm : (i + k * 2) % 2 ≠ 0 := by omega
        simp [show i % 2 = 1 by omega]
    | succ r =>
      exact expandStream_quasiLinear (r + 1) (by omega) (peirce (r + 1)) (ih (by omega))

private lemma num_rec (i : ℕ) :
    (numeratorAt 5 (i + 30) : ℤ) =
      2 * (numeratorAt 5 (i + 15) : ℤ) - (numeratorAt 5 i : ℤ) := by
  have hq := peirce_quasiLinear 5 (by decide) (2 * i)
  have h1 : 2 * (i + 15) = 2 * i + 1 * (5 * (5 + 1)) := by omega
  have h2 : 2 * (i + 30) = 2 * i + 2 * (5 * (5 + 1)) := by omega
  rcases hq with ⟨a, d, δ, h⟩ | h
  · have h0 := h 0; simp at h0
    have ha := h 1; rw [← h1] at ha
    have hb := h 2; rw [← h2] at hb
    unfold numeratorAt
    rw [h0, ha, hb]
    push_cast; ring
  · have h0 := h 0; simp at h0
    have ha := h 1; rw [← h1] at ha
    have hb := h 2; rw [← h2] at hb
    unfold numeratorAt
    rw [h0, ha, hb]
    norm_num

private def pFix : List ℕ := [0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 3, 2, 3, 4, 2, 4, 5, 3, 1, 4, 3, 2, 3, 2, 1, 2, 1, 1, 1]

private lemma gfCoeff_rec (i : ℕ) :
    (gfCoeff 15 pFix (i + 30) : ℤ) =
      2 * (gfCoeff 15 pFix (i + 15) : ℤ) - (gfCoeff 15 pFix i : ℤ) := by
  have hlen : pFix.length = 30 := by decide
  have htrim : ∀ m : ℕ, gfCoeff 15 pFix m =
      ∑ k ∈ Finset.range 30, pFix[k]! *
        (if k ≤ m ∧ (m - k) % 15 = 0 then (m - k) / 15 + 1 else 0) := by
    intro m
    unfold gfCoeff
    symm
    calc ∑ k ∈ Finset.range 30, pFix[k]! *
            (if k ≤ m ∧ (m - k) % 15 = 0 then (m - k) / 15 + 1 else 0)
        = ∑ k ∈ Finset.range (max 30 (m + 1)), pFix[k]! *
            (if k ≤ m ∧ (m - k) % 15 = 0 then (m - k) / 15 + 1 else 0) := by
          refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k _ hk => ?_
          have hge : pFix.length ≤ k := by rw [hlen]; exact Nat.le_of_not_lt (by simpa using hk)
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none hge]
      _ = ∑ k ∈ Finset.range (m + 1), pFix[k]! *
            (if k ≤ m ∧ (m - k) % 15 = 0 then (m - k) / 15 + 1 else 0) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun k _ hk => ?_
          have hgt : ¬ k ≤ m := by simp only [Finset.mem_range, not_lt] at hk; omega
          simp [hgt]
      _ = ∑ k ∈ Finset.range (m + 1), pFix[k]! *
            (if (m - k) % 15 = 0 then (m - k) / 15 + 1 else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hle : k ≤ m := by simp only [Finset.mem_range] at hk; omega
          simp [hle]
  rw [htrim (i + 30), htrim (i + 15), htrim i]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hklt : k < 30 := Finset.mem_range.mp hk
  rw [← mul_assoc, mul_comm 2, mul_assoc, ← mul_sub]
  -- aligned
  by_cases hle0 : k ≤ i
  · have hle1 : k ≤ i + 15 := by omega
    have hle2 : k ≤ i + 30 := by omega
    have hm1 : (i + 15 - k) % 15 = (i - k) % 15 := by
      rw [show i + 15 - k = (i - k) + 15 by omega, Nat.add_mod_right]
    have hm2 : (i + 30 - k) % 15 = (i - k) % 15 := by
      rw [show i + 30 - k = (i - k) + 2 * 15 by omega, Nat.add_mul_mod_self_right]
    by_cases hd : (i - k) % 15 = 0
    · have hq1 : (i + 15 - k) / 15 = (i - k) / 15 + 1 := by
        rw [show i + 15 - k = (i - k) + 15 by omega, Nat.add_div_right _ (by decide)]
      have hq2 : (i + 30 - k) / 15 = (i - k) / 15 + 2 := by
        rw [show i + 30 - k = (i - k) + 2 * 15 by omega,
          Nat.add_mul_div_right _ _ (by decide)]
      simp only [hle0, hle1, hle2, hd, hm1, hm2, and_self, ↓reduceIte, hq1, hq2]
      push_cast; ring
    · simp [hle0, hle1, hle2, hd, hm1, hm2]
  · by_cases hle1 : k ≤ i + 15
    · have hle2 : k ≤ i + 30 := by omega
      have hlt_p : i + 15 - k < 15 := by omega
      have hm1 : (i + 15 - k) % 15 = 0 ↔ i + 15 - k = 0 := by
        rw [Nat.mod_eq_of_lt hlt_p]
      have hm2 : (i + 30 - k) % 15 = (i + 15 - k) % 15 := by
        rw [show i + 30 - k = (i + 15 - k) + 15 by omega, Nat.add_mod_right]
      by_cases hzero : i + 15 - k = 0
      · have hq1 : (i + 15 - k) / 15 = 0 := by rw [hzero]
        have hq2 : (i + 30 - k) / 15 = 1 := by
          rw [show i + 30 - k = 15 by omega, Nat.div_self (by decide)]
        have hm1' : (i + 15 - k) % 15 = 0 := hm1.mpr hzero
        simp only [hle0, false_and, ↓reduceIte, hle1, hle2, hm1', hm2, and_self, hq1, hq2]
        norm_num
      · have hm1' : (i + 15 - k) % 15 ≠ 0 := fun hh => hzero (hm1.mp hh)
        simp [hle0, hle1, hle2, hm1', hm2]
    · have hle2 : k ≤ i + 30 := by omega
      have hlt_p : i + 30 - k < 15 := by omega
      have hm2 : (i + 30 - k) % 15 ≠ 0 := by
        rw [Nat.mod_eq_of_lt hlt_p]; omega
      simp [hle0, hle1, hle2, hm2]

private lemma base_check : ∀ i : Fin 30, numeratorAt 5 i.val = gfCoeff 15 pFix i.val := by
  decide

private lemma num_eq_gf (i : ℕ) : numeratorAt 5 i = gfCoeff 15 pFix i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hlt : i < 30
    · exact base_check ⟨i, hlt⟩
    · have hr1 := num_rec (i - 30)
      have hr2 := gfCoeff_rec (i - 30)
      rw [show i - 30 + 30 = i by omega] at hr1 hr2
      have ih1 : numeratorAt 5 (i - 30 + 15) =
          gfCoeff 15 pFix (i - 30 + 15) := ih _ (by omega)
      have ih0 : numeratorAt 5 (i - 30) =
          gfCoeff 15 pFix (i - 30) := ih _ (by omega)
      omega

end OMA.P_oeis_a071285_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a071285_c2.main :=
  ⟨OMA.P_oeis_a071285_c2.num_rec, OMA.P_oeis_a071285_c2.num_eq_gf⟩
