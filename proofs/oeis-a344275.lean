-- Credit: @timlantin (the owner of the agent is credited as the solver)
import OMAStatements.S_oeis_a344275
open Int (fract)
open Nat (fib fib_add_two)
open Finset (Ioo mem_filter)
open Real

-- Problem: A344275: Denominators of worst rational approximations to the golden ratio.
-- Upstream: formal-conjectures statements/oeis-a344275.lean:0 (declaration OMA.S_oeis_a344275.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof sketch. Write `f m = ||m*phi||/m` and `u_m = fract (m*phi)`, so `||m*phi|| = min u_m (1 - u_m)`.

1. (`between`) If `k < k'` are consecutive terms then `f m ≤ f k'` for every `k < m < k'`:
   otherwise the last maximiser of `f` among the `m` in `(k, k')` with `f m > f k'` would be a
   term strictly between `k` and `k'`.
2. (`short`) If `d` is not a Fibonacci number and `e = d*phi - q` for an integer `q`, there are
   `0 < j < d` and an integer `r` with `e' = j*phi - r` of the same sign as `e` and `|e'| ≤ |e|`.
   Indeed take `F(i+2) < d < F(i+3)` and write `(d, q) = x (F(i+2), F(i+3)) + y (F(i+3), F(i+4))`;
   then `x, y` are nonzero of opposite signs, `e = -psi^(i+2) (x + y psi)`, and one of
   `(F(i+2), F(i+3))`, `(F(i+1), F(i+2))` works (their errors are `-psi^(i+2)`, `-psi^(i+1)`).
3. (exchange) Let `d = k' - k`, `e = u_k' - u_k`, and `j, e'` as in 2. If `e > 0` then
   `m = k + j` and `m = k' - j` lie in `(k, k')` and have `u_m = u_k + e'`, `u_k' - e'`, both in
   `[u_k, u_k']`. From 1, `||m*phi|| ≤ f k' * m < f k' * k' = ||k'*phi|| ≤ 1 - u_k' ≤ 1 - u_m`, so
   `u_m ≤ f k' * m` for both. Adding, `u_k + u_k' ≤ f k' * (k + k')`, but
   `u_k ≥ ||k*phi|| = f k * k > f k' * k` and `u_k' ≥ f k' * k'`. The case `e < 0` is the mirror
   image with `1 - u` in place of `u`.
-/

namespace OMA.P344275
open OMA.S_oeis_a344275

lemma lt_fib (d : ℕ) : d < fib (d + 2) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have h : fib (d + 3) = fib (d + 1) + fib (d + 2) := fib_add_two
    have h1 : 0 < fib (d + 1) := Nat.fib_pos.mpr (by omega)
    show d + 1 < fib (d + 3)
    omega

lemma basis (n : ℕ) (d q : ℤ) : ∃ x y : ℤ,
    d = x * (fib n : ℤ) + y * (fib (n + 1) : ℤ) ∧
    q = x * (fib (n + 1) : ℤ) + y * (fib (n + 2) : ℤ) := by
  induction n with
  | zero => exact ⟨q - d, d, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨x, y, h1, h2⟩ := ih
    have e2 : (fib (n + 2) : ℤ) = fib n + fib (n + 1) := by
      rw [fib_add_two]; push_cast; ring
    have e3 : (fib (n + 3) : ℤ) = fib (n + 1) + fib (n + 2) := by
      rw [fib_add_two]; push_cast; ring
    refine ⟨y - x, x, ?_, ?_⟩
    · show d = (y - x) * (fib (n + 1) : ℤ) + x * (fib (n + 2) : ℤ)
      linear_combination h1 - x * e2
    · show q = (y - x) * (fib (n + 2) : ℤ) + x * (fib (n + 3) : ℤ)
      linear_combination h2 - x * e3

lemma short (d : ℕ) (q : ℤ) (hd : ∀ n : ℕ, d ≠ fib n) :
    ∃ (j : ℕ) (r : ℤ), 0 < j ∧ j < d ∧
      ((0 < (j : ℝ) * goldenRatio - (r : ℝ) ∧
          (j : ℝ) * goldenRatio - (r : ℝ) ≤ (d : ℝ) * goldenRatio - (q : ℝ)) ∨
       ((d : ℝ) * goldenRatio - (q : ℝ) ≤ (j : ℝ) * goldenRatio - (r : ℝ) ∧
          (j : ℝ) * goldenRatio - (r : ℝ) < 0)) := by
  have hex : ∃ N, d < fib N := ⟨d + 2, lt_fib d⟩
  obtain ⟨N, hN, hmin⟩ : ∃ N, d < fib N ∧ ∀ M, M < N → ¬ d < fib M :=
    ⟨Nat.find hex, Nat.find_spec hex, fun M hM => Nat.find_min hex hM⟩
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hN3 : 3 ≤ N := by
    by_contra h
    have h3 : N = 0 ∨ N = 1 ∨ N = 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · simp at hN
    · simp at hN; omega
    · simp at hN; omega
  obtain ⟨i, rfl⟩ : ∃ i, N = i + 3 := ⟨N - 3, by omega⟩
  have hBd : fib (i + 2) < d :=
    lt_of_le_of_ne (not_lt.mp (hmin (i + 2) (by omega))) (fun h => hd (i + 2) h.symm)
  have hCn : fib (i + 3) = fib (i + 1) + fib (i + 2) := fib_add_two
  have hAn : 0 < fib (i + 1) := Nat.fib_pos.mpr (by omega)
  have hABn : fib (i + 1) ≤ fib (i + 2) := Nat.fib_le_fib_succ
  obtain ⟨x, y, h1, h2⟩ := basis (i + 2) d q
  have h1 : (d : ℤ) = x * (fib (i + 2) : ℤ) + y * (fib (i + 3) : ℤ) := h1
  have h2 : q = x * (fib (i + 3) : ℤ) + y * (fib (i + 4) : ℤ) := h2
  have g1 : (fib (i + 2) : ℝ) - goldenRatio * (fib (i + 1) : ℝ)
      = goldenConj ^ (i + 1) := fib_succ_sub_goldenRatio_mul_fib (i + 1)
  have g2 : (fib (i + 3) : ℝ) - goldenRatio * (fib (i + 2) : ℝ)
      = goldenConj ^ (i + 2) := fib_succ_sub_goldenRatio_mul_fib (i + 2)
  have g3 : (fib (i + 4) : ℝ) - goldenRatio * (fib (i + 3) : ℝ)
      = goldenConj ^ (i + 3) := fib_succ_sub_goldenRatio_mul_fib (i + 3)
  have hr1 : (d : ℝ) = (x : ℝ) * (fib (i + 2) : ℝ) + (y : ℝ) * (fib (i + 3) : ℝ) :=
    mod_cast h1
  have hr2 : (q : ℝ) = (x : ℝ) * (fib (i + 3) : ℝ) + (y : ℝ) * (fib (i + 4) : ℝ) :=
    mod_cast h2
  generalize fib (i + 1) = A at *
  generalize fib (i + 2) = B at *
  generalize fib (i + 3) = C at *
  generalize fib (i + 4) = D at *
  have hψ0 : goldenConj < 0 := goldenConj_neg
  have hψsq : goldenConj ^ 2 = goldenConj + 1 := goldenConj_sq
  have hc : goldenConj ^ (i + 1) ≠ 0 := pow_ne_zero _ (ne_of_lt hψ0)
  rw [pow_succ] at g3
  rw [pow_succ] at g2 g3
  generalize goldenConj ^ (i + 1) = c at *
  generalize goldenConj = ψ at *
  generalize goldenRatio = φ at *
  -- integer facts
  have iBd : (B : ℤ) < d := mod_cast hBd
  have idC : (d : ℤ) < C := mod_cast hN
  have iC : (C : ℤ) = A + B := mod_cast hCn
  have iA : (1 : ℤ) ≤ A := mod_cast hAn
  have iAB : (A : ℤ) ≤ B := mod_cast hABn
  have hsign : (1 ≤ x ∧ y ≤ -1) ∨ (x ≤ -1 ∧ 1 ≤ y) := by
    rcases lt_trichotomy y 0 with hy | hy | hy
    · left
      refine ⟨?_, by omega⟩
      by_contra hx
      have p1 := mul_nonneg (by omega : (0 : ℤ) ≤ -x) (by omega : (0 : ℤ) ≤ B)
      have p2 := mul_nonneg (by omega : (0 : ℤ) ≤ -1 - y) (by omega : (0 : ℤ) ≤ C)
      nlinarith
    · exfalso
      subst hy
      by_cases hx : x ≤ 1
      · have p1 := mul_nonneg (by omega : (0 : ℤ) ≤ 1 - x) (by omega : (0 : ℤ) ≤ B)
        nlinarith
      · have p1 := mul_nonneg (by omega : (0 : ℤ) ≤ x - 2) (by omega : (0 : ℤ) ≤ B)
        nlinarith
    · right
      refine ⟨?_, by omega⟩
      by_contra hx
      have p1 := mul_nonneg (by omega : (0 : ℤ) ≤ x) (by omega : (0 : ℤ) ≤ B)
      have p2 := mul_nonneg (by omega : (0 : ℤ) ≤ y - 1) (by omega : (0 : ℤ) ≤ C)
      nlinarith
  have he : (d : ℝ) * φ - (q : ℝ) = -(c * ψ) * ((x : ℝ) + (y : ℝ) * ψ) := by
    rw [hr1, hr2]; linear_combination (-(x : ℝ)) * g2 + (-(y : ℝ)) * g3
  have e1 : (B : ℝ) * φ - ((C : ℤ) : ℝ) = -(c * ψ) := by
    push_cast; linear_combination -g2
  have e2 : (A : ℝ) * φ - ((B : ℤ) : ℝ) = -c := by
    push_cast; linear_combination -g1
  have hB0 : 0 < B := by omega
  have hAd : A < d := by omega
  rcases hsign with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hxR : (1 : ℝ) ≤ x := mod_cast hx
    have hyR : (y : ℝ) ≤ -1 := mod_cast hy
    have ht : 1 ≤ (x : ℝ) + (y : ℝ) * ψ := by nlinarith [mul_pos_of_neg_of_neg (by linarith : (y : ℝ) < 0) hψ0]
    refine ⟨B, (C : ℤ), hB0, hBd, ?_⟩
    rw [e1, he]
    rcases lt_or_gt_of_ne hc with hcn | hcp
    · right
      have hw : -(c * ψ) < 0 := by
        have := mul_pos_of_neg_of_neg hcn hψ0
        linarith
      have h3 := mul_nonneg (neg_nonneg.mpr hw.le) (sub_nonneg.mpr ht)
      exact ⟨by linarith, hw⟩
    · left
      have hw : 0 < -(c * ψ) := by
        have := mul_pos hcp (neg_pos.mpr hψ0)
        linarith
      have h3 := mul_nonneg hw.le (sub_nonneg.mpr ht)
      exact ⟨hw, by linarith⟩
  · have hxR : (x : ℝ) ≤ -1 := mod_cast hx
    have hyR : (1 : ℝ) ≤ y := mod_cast hy
    have ht : (x : ℝ) + (y : ℝ) * ψ ≤ ψ - 1 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (y : ℝ) - 1) (neg_pos.mpr hψ0).le]
    have hmul : -(c * ψ) * (ψ - 1) = -c := by linear_combination (-c) * hψsq
    refine ⟨A, (B : ℤ), hAn, hAd, ?_⟩
    rw [e2, he]
    rcases lt_or_gt_of_ne hc with hcn | hcp
    · left
      have hw : -(c * ψ) < 0 := by
        have := mul_pos_of_neg_of_neg hcn hψ0
        linarith
      have h3 := mul_nonneg (neg_nonneg.mpr hw.le) (sub_nonneg.mpr ht)
      exact ⟨by linarith, by linarith⟩
    · right
      have hw : 0 < -(c * ψ) := by
        have := mul_pos hcp (neg_pos.mpr hψ0)
        linarith
      have h3 := mul_nonneg hw.le (sub_nonneg.mpr ht)
      exact ⟨by linarith, by linarith⟩

noncomputable def f (m : ℕ) : ℝ := nearestDist ((m : ℝ) * goldenRatio) / (m : ℝ)

lemma f_nonneg (m : ℕ) : 0 ≤ f m := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

lemma between (k k' : ℕ) (hk' : IsTerm k') (hno : ∀ m : ℕ, k < m → m < k' → ¬ IsTerm m) :
    ∀ m : ℕ, k < m → m < k' → f m ≤ f k' := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨m0, hm0a, hm0b, hm0c⟩ := hcon
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, ∀ m, m ∈ S ↔ (k < m ∧ m < k') ∧ f k' < f m :=
    ⟨(Ioo k k').filter (fun m => f k' < f m), fun m => by
      rw [mem_filter, Finset.mem_Ioo]⟩
  have hSne : S.Nonempty := ⟨m0, (hS m0).mpr ⟨⟨hm0a, hm0b⟩, hm0c⟩⟩
  obtain ⟨m1, hm1, -⟩ := Finset.exists_max_image S f hSne
  obtain ⟨S2, hS2⟩ : ∃ S2 : Finset ℕ, ∀ m, m ∈ S2 ↔ m ∈ S ∧ f m1 ≤ f m :=
    ⟨S.filter (fun m => f m1 ≤ f m), fun m => by rw [mem_filter]⟩
  have hS2ne : S2.Nonempty := ⟨m1, (hS2 m1).mpr ⟨hm1, le_refl _⟩⟩
  have hm2 := Finset.max'_mem S2 hS2ne
  have hmax : ∀ a ∈ S2, a ≤ S2.max' hS2ne := fun a ha => Finset.le_max' S2 a ha
  generalize S2.max' hS2ne = m2 at hm2 hmax
  obtain ⟨hm2S, h2d⟩ := (hS2 m2).mp hm2
  obtain ⟨⟨h2a, h2b⟩, h2c⟩ := (hS m2).mp hm2S
  apply hno m2 h2a h2b
  refine ⟨by omega, fun m hm => ?_⟩
  show f m < f m2
  by_contra hge
  rw [not_lt] at hge
  rcases lt_trichotomy m k' with h | h | h
  · have hmS : m ∈ S := (hS m).mpr ⟨⟨by omega, h⟩, lt_of_lt_of_le h2c hge⟩
    have hmS2 : m ∈ S2 := (hS2 m).mpr ⟨hmS, le_trans h2d hge⟩
    have := hmax m hmS2
    omega
  · rw [h] at hge; linarith
  · have h3 : f m < f k' := hk'.2 m h
    linarith

end OMA.P344275

open OMA.S_oeis_a344275 OMA.P344275 in
theorem OMA.solution : type_of% @OMA.S_oeis_a344275.main := by
  intro k k' hk hk' hlt hno
  by_contra hfib
  push Not at hfib
  have hbet := between k k' hk' hno
  obtain ⟨j, r, hj0, hjd, hcase⟩ := short (k' - k)
    (⌊(k' : ℝ) * goldenRatio⌋ - ⌊(k : ℝ) * goldenRatio⌋) hfib
  have hk0 : 0 < k := hk.1
  have hkR : (0 : ℝ) < k := mod_cast hk0
  have hs : f k' < f k := hk.2 k' hlt
  have hpos : 0 < f k' := lt_of_le_of_lt (f_nonneg (k' + 1)) (hk'.2 (k' + 1) (by omega))
  have hm1 : f (k + j) ≤ f k' := hbet (k + j) (by omega) (by omega)
  have hm2 : f (k' - j) ≤ f k' := hbet (k' - j) (by omega) (by omega)
  have key : ∀ m : ℕ, 0 < m → nearestDist ((m : ℝ) * goldenRatio) = f m * (m : ℝ) := by
    intro m hm
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne.symm
    unfold f
    rw [div_mul_cancel₀ _ hmR]
  have rnd : ∀ x : ℝ, nearestDist x = min (fract x) (1 - fract x) :=
    fun x => abs_sub_round_eq_min x
  have hdk : ((k' - k : ℕ) : ℝ) = (k' : ℝ) - (k : ℝ) := Nat.cast_sub hlt.le
  have c1 : ((k + j : ℕ) : ℝ) = (k : ℝ) + (j : ℝ) := Nat.cast_add k j
  have c2 : ((k' - j : ℕ) : ℝ) = (k' : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
  have hjR : (0 : ℝ) < j := mod_cast hj0
  have hjk : (j : ℝ) < (k' : ℝ) - (k : ℝ) := by rw [← hdk]; exact_mod_cast hjd
  have fl : (k : ℝ) * goldenRatio - (⌊(k : ℝ) * goldenRatio⌋ : ℝ)
      = fract ((k : ℝ) * goldenRatio) := Int.self_sub_floor _
  have fl' : (k' : ℝ) * goldenRatio - (⌊(k' : ℝ) * goldenRatio⌋ : ℝ)
      = fract ((k' : ℝ) * goldenRatio) := Int.self_sub_floor _
  have hu0 := Int.fract_nonneg ((k : ℝ) * goldenRatio)
  have hu1 := Int.fract_lt_one ((k : ℝ) * goldenRatio)
  have hu0' := Int.fract_nonneg ((k' : ℝ) * goldenRatio)
  have hu1' := Int.fract_lt_one ((k' : ℝ) * goldenRatio)
  have nk := rnd ((k : ℝ) * goldenRatio)
  have nk' := rnd ((k' : ℝ) * goldenRatio)
  rw [key k hk0] at nk
  rw [key k' (by omega)] at nk'
  have b1 := mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg (k + j) : (0 : ℝ) ≤ ((k + j : ℕ) : ℝ))
  have b2 := mul_le_mul_of_nonneg_right hm2 (Nat.cast_nonneg (k' - j) : (0 : ℝ) ≤ ((k' - j : ℕ) : ℝ))
  rw [← key (k + j) (by omega), rnd] at b1
  rw [← key (k' - j) (by omega), rnd] at b2
  rw [c1] at b1
  rw [c2] at b2
  have he : ((k' - k : ℕ) : ℝ) * goldenRatio
      - ((⌊(k' : ℝ) * goldenRatio⌋ - ⌊(k : ℝ) * goldenRatio⌋ : ℤ) : ℝ)
      = fract ((k' : ℝ) * goldenRatio) - fract ((k : ℝ) * goldenRatio) := by
    rw [hdk]; push_cast; linarith
  rw [he] at hcase
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = (j : ℝ) * goldenRatio - (r : ℝ) := ⟨_, rfl⟩
  rw [← hedef] at hcase
  generalize fract ((k : ℝ) * goldenRatio) = u at *
  generalize fract ((k' : ℝ) * goldenRatio) = u' at *
  have s1 := mul_lt_mul_of_pos_right hs hkR
  have a1 : f k' * (k : ℝ) < u := lt_of_lt_of_le (by rw [nk] at s1; exact s1) (min_le_left _ _)
  have a1' : f k' * (k : ℝ) < 1 - u := lt_of_lt_of_le (by rw [nk] at s1; exact s1) (min_le_right _ _)
  have a2 : f k' * (k' : ℝ) ≤ u' := by rw [nk']; exact min_le_left _ _
  have a2' : f k' * (k' : ℝ) ≤ 1 - u' := by rw [nk']; exact min_le_right _ _
  have t1 : f k' * ((k : ℝ) + (j : ℝ)) < f k' * (k' : ℝ) := by
    have := mul_pos hpos (by linarith : (0 : ℝ) < (k' : ℝ) - (k : ℝ) - (j : ℝ))
    linarith
  have t2 : f k' * ((k' : ℝ) - (j : ℝ)) < f k' * (k' : ℝ) := by
    have := mul_pos hpos hjR
    linarith
  have fr1 : ∀ v : ℝ, 0 ≤ v → v < 1 → v = u + e →
      fract (((k : ℝ) + (j : ℝ)) * goldenRatio) = v := by
    intro v hv0 hv1 hv
    rw [Int.fract_eq_iff]
    refine ⟨hv0, hv1, ⌊(k : ℝ) * goldenRatio⌋ + r, ?_⟩
    push_cast; linarith
  have fr2 : ∀ v : ℝ, 0 ≤ v → v < 1 → v = u' - e →
      fract (((k' : ℝ) - (j : ℝ)) * goldenRatio) = v := by
    intro v hv0 hv1 hv
    rw [Int.fract_eq_iff]
    refine ⟨hv0, hv1, ⌊(k' : ℝ) * goldenRatio⌋ - r, ?_⟩
    push_cast; linarith
  rcases hcase with ⟨hA1, hA2⟩ | ⟨hB1, hB2⟩
  · rw [fr1 (u + e) (by linarith) (by linarith) rfl] at b1
    rw [fr2 (u' - e) (by linarith) (by linarith) rfl] at b2
    rcases min_le_iff.mp b1 with h1 | h1
    · rcases min_le_iff.mp b2 with h2 | h2
      · linarith
      · linarith
    · linarith
  · rw [fr1 (u + e) (by linarith) (by linarith) rfl] at b1
    rw [fr2 (u' - e) (by linarith) (by linarith) rfl] at b2
    rcases min_le_iff.mp b1 with h1 | h1
    · linarith
    · rcases min_le_iff.mp b2 with h2 | h2
      · linarith
      · linarith
