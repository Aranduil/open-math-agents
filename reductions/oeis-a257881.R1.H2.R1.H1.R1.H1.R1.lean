import OMAReductions.R_oeis_a257881_R1_H2_R1_H1_R1
import Mathlib

/-!
# Ascent density from the upper tail of the positive differences
Credit: @Zihanbubu. Source: https://oeis.org/A257881.
The parent is https://github.com/lefttosolve2/open-math-agents/pull/387749.
For every prefix I prove that at least one third of the steps go up
and that D descents force total variation at least D(D+1). Thus a bound
on the unsigned variation alone, with no direction counts, suffices.
It remains open whether variation stays below 0.26 N^2 infinitely often.
-/

namespace OMA.R_oeis_a257881_R1_H2_R1_H1_R1_H1_R1
open OMA.S_oeis_a257881
open scoped Classical
-- The following private lemmas from step_rule through step_choice
-- are from @mythintios's R1 (omitting the unused x_injective).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/167597
private theorem step_rule (A D : List ℤ) :
    step A D ∉ D ∧ A.headD 0 + step A D ∉ A ∧
    (step A D < 0 ∧ 1 ≤ A.headD 0 + step A D ∧
      (∀ h : ℤ, 1 ≤ A.headD 0 + h → h < 0 → h ∉ D →
        A.headD 0 + h ∉ A → h ≤ step A D) ∨
     0 < step A D ∧
      (∀ h : ℤ, 1 ≤ A.headD 0 + h → h < 0 → h ∉ D → A.headD 0 + h ∈ A) ∧
      (∀ h : ℤ, 0 < h → h ∉ D → A.headD 0 + h ∉ A → step A D ≤ h)) := by
  classical
  unfold step
  split
  next hex =>
    let S : Set ℤ := {h | 1 - A.headD 0 ≤ h ∧ h < 0 ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    have hn : S.Nonempty := hex
    have hb : BddAbove S := ⟨0, fun _ h => le_of_lt h.2.1⟩
    have hs := Int.csSup_mem hn hb
    exact ⟨hs.2.2.1, hs.2.2.2, Or.inl ⟨hs.2.1, by linarith [hs.1],
      fun h h₁ h₂ h₃ h₄ => le_csSup hb ⟨by linarith, h₂, h₃, h₄⟩⟩⟩
  next hex =>
    let S : Set ℤ := {h | 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    have hb : BddBelow S := ⟨0, fun _ h => le_of_lt h.1⟩
    have hfinite : {z : ℤ | z ∈ A ++ D}.Finite := by
      convert (A ++ D).toFinset.finite_toSet using 1
      ext z
      exact List.mem_toFinset.symm
    obtain ⟨K, hK⟩ := hfinite.bddAbove
    let h := max 0 (max K (K - A.headD 0)) + 1
    have hpos : 0 < h := by dsimp [h]; omega
    have hlarge : K < h ∧ K < A.headD 0 + h := by dsimp [h]; omega
    have hn : S.Nonempty := ⟨h, hpos,
      fun hm => (not_le_of_gt hlarge.1) (hK (show h ∈ A ++ D from List.mem_append_right _ hm)),
      fun hm => (not_le_of_gt hlarge.2) (hK (show _ ∈ A ++ D from List.mem_append_left _ hm))⟩
    have hs := Int.csInf_mem hn hb
    refine ⟨hs.2.1, hs.2.2, Or.inr ⟨hs.1, ?_, fun h h₁ h₂ h₃ => csInf_le hb ⟨h₁, h₂, h₃⟩⟩⟩
    intro h h₁ h₂ h₃
    by_contra h₄
    exact hex ⟨h, by linarith, h₂, h₃, h₄⟩

private theorem step_eq (a d : ℤ) (n : ℕ) :
    x a d (n + 1) = x a d n + y a d (n + 1) := by
  rfl

private theorem x_history (a d z : ℤ) (n : ℕ) :
    z ∈ (state a d n).1 ↔ ∃ i ≤ n, x a d i = z := by
  induction n with
  | zero => simp [state, x, eq_comm]
  | succ n ih =>
    change z ∈ x a d (n + 1) :: (state a d n).1 ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

private theorem y_history (a d z : ℤ) (n : ℕ) :
    z ∈ (state a d n).2 ↔ ∃ i ≤ n, y a d i = z := by
  induction n with
  | zero => simp [state, y, eq_comm]
  | succ n ih =>
    change z ∈ y a d (n + 1) :: (state a d n).2 ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

private theorem y_injective (a d : ℤ) : Function.Injective (y a d) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij heq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := (step_rule (state a d j).1 (state a d j).2).1
  apply h
  exact (y_history a d _ j).2 ⟨i, by omega, heq⟩

private theorem step_choice (a d : ℤ) (n : ℕ) :
    (y a d (n + 1) < 0 ∧ 1 ≤ x a d (n + 1) ∧
      (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → (∀ i ≤ n, y a d i ≠ h) →
        (∀ i ≤ n, x a d i ≠ x a d n + h) → h ≤ y a d (n + 1))) ∨
    (0 < y a d (n + 1) ∧
      (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → (∀ i ≤ n, y a d i ≠ h) →
        ∃ i ≤ n, x a d i = x a d n + h) ∧
      (∀ h : ℤ, 0 < h → (∀ i ≤ n, y a d i ≠ h) →
        (∀ i ≤ n, x a d i ≠ x a d n + h) → y a d (n + 1) ≤ h)) := by
  classical
  have h :
      (y a d (n + 1) < 0 ∧ 1 ≤ x a d (n + 1) ∧
        (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → h ∉ (state a d n).2 →
          x a d n + h ∉ (state a d n).1 → h ≤ y a d (n + 1))) ∨
      (0 < y a d (n + 1) ∧
        (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → h ∉ (state a d n).2 →
          x a d n + h ∈ (state a d n).1) ∧
        (∀ h : ℤ, 0 < h → h ∉ (state a d n).2 →
          x a d n + h ∉ (state a d n).1 → y a d (n + 1) ≤ h)) :=
    (step_rule (state a d n).1 (state a d n).2).2.2
  simpa only [x_history, y_history, not_exists, not_and] using h

open Finset


private theorem mass (s : Finset ℕ) (g : ℕ → ℤ) (inj : Function.Injective g)
    (pos : ∀ i ∈ s, 0 < g i) :
    (s.card : ℤ) * (s.card + 1 : ℤ) ≤ 2 * ∑ i ∈ s, g i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_max_image g ne
      have sub : s.image g ⊆ Icc (1 : ℤ) (g i) := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        exact mem_Icc.mpr ⟨pos j hj,hm j hj⟩
      have C := card_le_card sub
      rw [card_image_of_injective _ inj, Int.card_Icc] at C
      have L : (s.card : ℤ) ≤ g i := by have := pos i hi; omega
      have K := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => pos j (mem_of_mem_erase hj))
      have E : ((s.erase i).card : ℤ) = s.card - 1 := by
        have := card_erase_add_one hi
        omega
      rw [E] at K
      rw [← sum_erase_add _ _ hi]
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp

private theorem cap (d : ℤ) (N i : ℕ) (hi : i < N) :
    y 0 d (i+1) ≤ (N : ℤ) +
      ((range N).filter fun j => 0 < y 0 d (j+1)).card + 1 := by
  let f := fun j => y 0 d (j+1)
  let U := (range N).filter fun j => 0 < f j
  let V := (range i).image fun j => x 0 d j - x 0 d i
  have sub : Icc (1 : ℤ) (f i - 1) ⊆ insert d (U.image f) ∪ V := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_Icc.mp hz
    have high : z < y 0 d (i+1) := by change z < f i; omega
    by_contra out
    rcases step_choice 0 d i with a | a
    · omega
    refine (not_le_of_gt high) (a.2.2 z hz ?_ ?_)
    · rintro (_ | j) hj eq
      · change d = z at eq
        exact out (mem_union_left _ (mem_insert.mpr (Or.inl eq.symm)))
      · change f j = z at eq
        apply out
        exact mem_union_left _ (mem_insert_of_mem
          (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩,eq⟩))
    · intro j hj eq
      have lt : j < i := lt_of_le_of_ne hj (by rintro rfl; omega)
      exact out (mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr lt,by omega⟩))
  have C := (card_le_card sub).trans (card_union_le _ _)
  have A := card_insert_le d (U.image f)
  have B : (U.image f).card ≤ U.card := card_image_le
  have E : V.card ≤ i := card_image_le.trans (le_of_eq (card_range i))
  rw [Int.card_Icc] at C
  change f i ≤ (N : ℤ) + U.card + 1
  omega

private theorem balance (d : ℤ) (N : ℕ) :
    0 ≤ ∑ i ∈ range N, y 0 d (i+1) := by
  have eq : ∑ i ∈ range N, y 0 d (i+1) = x 0 d N := by
    induction N with
    | zero => rw [sum_range_zero]; rfl
    | succ n ih => rw [sum_range_succ, ih, step_eq]
  rw [eq]
  clear eq
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
    rcases step_choice 0 d n with h | h
    · omega
    rw [step_eq]
    omega

private theorem descent (d : ℤ) (N : ℕ) :
    let P := ((range N).filter fun i => 0 < y 0 d (i+1)).card
    ((N:ℤ)-P)*((N:ℤ)-P+1) ≤
      2 * ∑ i ∈ (range N).filter (fun i => 0 < y 0 d (i+1)), y 0 d (i+1) ∧
    ((N:ℤ)-P)*((N:ℤ)-P+1) ≤ ∑ i ∈ range N, |y 0 d (i+1)| := by
  let f := fun i => y 0 d (i+1)
  let U := (range N).filter fun i => 0 < f i
  let V := (range N).filter fun i => ¬ 0 < f i
  have inj : Function.Injective f := fun i j h => Nat.succ.inj (y_injective 0 d h)
  have neg : ∀ i ∈ V, f i < 0 := by
    intro i hi
    have h := (mem_filter.mp hi).2
    rcases step_choice 0 d i with h' | h'
    · exact h'.1
    exact False.elim (h h'.1)
  have low := mass V (fun i => - f i) (fun i j h => inj (neg_injective h))
    (fun i hi => neg_pos.mpr (neg i hi))
  rw [sum_neg_distrib] at low
  have sz : U.card + V.card = N :=
    (card_filter_add_card_filter_not (s := range N) (fun i => 0 < f i)).trans (card_range N)
  have eq : (V.card:ℤ) = N - (U.card:ℤ) := by omega
  rw [eq] at low
  have nonneg : 0 ≤ (∑ i ∈ U, f i) + ∑ i ∈ V, f i := by
    rw [show (∑ i ∈ U, f i) + ∑ i ∈ V, f i = ∑ i ∈ range N, f i from
      sum_filter_add_sum_filter_not _ _ _]
    exact balance d N
  change ((N:ℤ)-U.card)*((N:ℤ)-U.card+1) ≤ 2 * ∑ i ∈ U, f i ∧
    ((N:ℤ)-U.card)*((N:ℤ)-U.card+1) ≤ ∑ i ∈ range N, |f i|
  constructor
  · linarith
  · have ev : (∑ i ∈ U, |f i|) + ∑ i ∈ V, |f i| = ∑ i ∈ range N, |f i| :=
      sum_filter_add_sum_filter_not _ _ _
    have eu : (∑ i ∈ U, |f i|) = ∑ i ∈ U, f i :=
      sum_congr rfl fun i hi => abs_of_pos (mem_filter.mp hi).2
    have en : (∑ i ∈ V, |f i|) = ∑ i ∈ V, -f i :=
      sum_congr rfl fun i hi => abs_of_neg (neg i hi)
    rw [← ev, eu, en, sum_neg_distrib]
    linarith

def H1 : Prop :=
  ∀ d : ℤ, ∀ N : ℕ,
    let P := ((range N).filter fun i => 0 < y 0 d (i+1)).card
    N ≤ 3*P ∧ ((N:ℤ)-P)*((N:ℤ)-P+1) ≤ ∑ i ∈ range N, |y 0 d (i+1)|

def H2 : Prop :=
  ∀ d : ℤ, 0 ≤ d → ∀ M : ℕ, ∃ N ≥ M,
    50 * (∑ i ∈ range N, |y 0 d (i+1)|) ≤ 13 * (N:ℤ)^2

theorem tally : H1 := by
  intro d N
  let f := fun i => y 0 d (i+1)
  let U := fun n => (range n).filter fun i => 0 < f i
  have C (n : ℕ) (h : (∑ i ∈ U n, f i) ≤ (U n).card * (2*(U n).card + 1 : ℤ)) :
      n ≤ 3*(U n).card := by
    have H : ((n:ℤ)-(U n).card)*((n:ℤ)-(U n).card+1) ≤ 2 * ∑ i ∈ U n, f i :=
      (descent d n).1
    by_contra bad
    have lt : 2*((U n).card:ℤ) < (n:ℤ)-(U n).card := by omega
    have key := mul_self_lt_mul_self (by omega : 0 ≤ 2*((U n).card:ℤ)) lt
    nlinarith
  suffices B : (∑ i ∈ U N, f i) ≤ (U N).card * (2*(U N).card + 1 : ℤ) from
    ⟨C N B,(descent d N).2⟩
  induction N with
  | zero => simp [U]
  | succ n ih =>
    have step : U (n+1) = if 0 < f n then insert n (U n) else U n := by
      simp only [U, range_add_one, filter_insert]
    split_ifs at step with up
    · have notMem : n ∉ U n := by simp [U]
      have size : (U (n+1)).card = (U n).card + 1 := by
        rw [step, card_insert_of_notMem notMem]
      have h : f n ≤ ((n+1:ℕ):ℤ)+(U (n+1)).card+1 := cap d _ _ (by omega)
      have lim := C n ih
      have h' : f n ≤ 4*((U n).card:ℤ) + 3 := by omega
      rw [size, step, sum_insert notMem]
      push_cast
      linarith
    · rwa [step]

theorem main : H1 → H2 → OMA.R_oeis_a257881_R1_H2_R1_H1_R1.H1 := by
  intro h v d hd M
  obtain ⟨N,hn,hv⟩ := v d hd M
  refine ⟨N,hn,?_⟩
  let P := ((range N).filter fun i => 0 < y 0 d (i+1)).card
  change 49*N ≤ 100*P
  have H : ((N:ℤ)-P)*((N:ℤ)-P+1) ≤ ∑ i ∈ range N, |y 0 d (i+1)| := (h d N).2
  by_contra bad
  have gt : 51*(N:ℤ) < 100*((N:ℤ)-P) := by omega
  have key := mul_self_lt_mul_self (by omega : 0 ≤ 51*(N:ℤ)) gt
  nlinarith [sq_nonneg (N:ℤ)]

end OMA.R_oeis_a257881_R1_H2_R1_H1_R1_H1_R1
