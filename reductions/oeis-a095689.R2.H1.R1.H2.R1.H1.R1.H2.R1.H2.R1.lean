import OMAReductions.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Absolute dispersion of extrapolations in the greedy AP rule
Credit: @Zihanbubu. Source: https://oeis.org/A095689.
Use the row before the greedy choice. Its forbidden extrapolations
may cluster around an arbitrary center, different in each row. Their
total absolute deviation bounds the square of the positive overshoot.
The required averaged concentration estimate remains open.
The forbidden-value interpretation also appears in the R2 reduction by
@parton69, credit there to Peter Hegarty, @kazionovm and @gblacher2.
Source: https://doi.org/10.37236/1792
-/

namespace OMA.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a095689 (terms A094870)
open Finset

private lemma length_terms (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [terms]
      simp [ih]

private lemma blocker (n t : ℕ) (hn : 2 ≤ n) (ht : 0 < t) (small : t < A094870 n)
    (fresh : t ∉ terms (n-1)) :
    let l := terms (n-1)
    let p := fun i => 2*l.getD (n-1-i) 0 - l.getD (n-1-2*i) 0
    ∃ i ∈ Icc 1 ((n-1)/2), p i = t := by
  let l := terms (n-1)
  let allowed := {v : ℕ | 0 < v ∧ v ∉ l ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (v:ℤ) - l.getD (n-1-i) 0 ≠ (l.getD (n-1-i) 0:ℤ) - l.getD (n-1-2*i) 0}
  have val : A094870 n = sInf allowed := by
    obtain ⟨m,hm⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    subst n
    have eq : terms (m+2) = terms (m+1) ++ [sInf allowed] := by
      rw [terms]
      rfl
    rw [A094870,eq]
    simp
  have notok : ¬ ∀ i : ℕ, 1 ≤ i → 2*i < n →
      (t:ℤ) - l.getD (n-1-i) 0 ≠ (l.getD (n-1-i) 0:ℤ) - l.getD (n-1-2*i) 0 := by
    intro ok
    rw [val] at small
    exact (Nat.not_le_of_lt small) (Nat.sInf_le (show t ∈ allowed from ⟨ht,fresh,ok⟩))
  push Not at notok
  obtain ⟨i,hi,hj,eq⟩ := notok
  refine ⟨i,mem_Icc.mpr ⟨hi,by omega⟩,?_⟩
  change 2*l.getD (n-1-i) 0 - l.getD (n-1-2*i) 0 = t
  omega

/-- Quadratic control for any center, including a median. -/
def H1 : Prop := ∀ n c : ℕ, 1 ≤ n →
  let l := terms (n-1)
  let p := fun i => 2*l.getD (n-1-i) 0 - l.getD (n-1-2*i) 0
  (A094870 n - (n+1))^2 ≤ 8 * ∑ i ∈ Icc 1 ((n-1)/2), Nat.dist (p i) c

/-- Subcubic aggregate absolute deviation of the rows. No center
is prescribed, and no distance to the next chosen value occurs. -/
def H2 : Prop := ∀ K : ℕ, ∃ M : ℕ, ∀ N ≥ M, ∃ c : ℕ → ℕ,
  K * (∑ n ∈ Icc 1 N,
    let l := terms (n-1)
    let p := fun i => 2*l.getD (n-1-i) 0 - l.getD (n-1-2*i) 0
    ∑ i ∈ Icc 1 ((n-1)/2), Nat.dist (p i) (c n)) ≤ N^3

theorem scatter : H1 := by
  intro n c hn
  by_cases sm : A094870 n ≤ n+1
  · simp [Nat.sub_eq_zero_of_le sm]
  have htwo : 2 ≤ n := by
    by_contra! h
    have h1 : n = 1 := by omega
    subst n
    exact sm (by change 1 ≤ 1+1; decide)
  let l := terms (n-1)
  let p := fun i => 2*l.getD (n-1-i) 0 - l.getD (n-1-2*i) 0
  let D := A094870 n - (n+1)
  let r := D/4
  let I := Icc 1 ((n-1)/2)
  let F := I.filter (fun i => r < Nat.dist (p i) c)
  let W := Icc (c-r) (c+r)
  have cover : Icc 1 (A094870 n-1) ⊆ (l.toFinset ∪ W) ∪ F.image p := by
    intro t ht
    obtain ⟨pos,lt⟩ := mem_Icc.mp ht
    by_cases old : t ∈ l
    · exact mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr old))
    obtain ⟨i,hi,he⟩ := blocker n t htwo pos (by omega) old
    change p i = t at he
    by_cases near : Nat.dist (p i) c ≤ r
    · rw [he] at near
      unfold Nat.dist at near
      exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega,by omega⟩))
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by omega⟩,he⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  have len : l.toFinset.card ≤ n-1 :=
    (List.toFinset_card_le l).trans (length_terms (n-1)).le
  have width : W.card ≤ 2*r+1 := by unfold W; rw [Nat.card_Icc]; omega
  have u := card_union_le l.toFinset W
  have v : (F.image p).card ≤ F.card := card_image_le
  rw [Nat.card_Icc] at count
  have costly : D ≤ 2*F.card := by unfold r at width; unfold D at width ⊢; omega
  have radius : D ≤ 4*(r+1) := by unfold r; omega
  have pay : F.card*(r+1) ≤ ∑ i ∈ I, Nat.dist (p i) c := by
    calc
      _ = ∑ _i ∈ F, (r+1) := by simp
      _ ≤ ∑ i ∈ F, Nat.dist (p i) c := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  calc
    D^2 ≤ 2*F.card*(4*(r+1)) := by rw [sq]; exact Nat.mul_le_mul costly radius
    _ = 8*(F.card*(r+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 8 pay

theorem main : H1 → H2 → OMA.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro point small L
  obtain ⟨M,hm⟩ := small (128*L^2)
  refine ⟨max M (4*L), fun N hn => ?_⟩
  obtain ⟨c,hc⟩ := hm N ((le_max_left _ _).trans hn)
  have big : 4*L ≤ N := (le_max_right _ _).trans hn
  let D := fun n : ℕ => A094870 n - (n+1)
  let I := Icc 1 N
  have sz : I.card = N := by simp [I]
  have mass := sum_le_sum (s := I) (fun n h => point n (c n) (mem_Icc.mp h).1)
  dsimp only at mass hc
  rw [← mul_sum] at mass
  have cost : 16*L^2*(∑ i ∈ I, (D i)^2) ≤ N^3 := by
    refine (Nat.mul_le_mul_left (16*L^2) mass).trans ?_
    rw [← mul_assoc,show 16*L^2*8 = 128*L^2 by ring]
    exact hc
  have cs := sq_sum_le_card_mul_sum_sq (s := I) (f := D)
  rw [sz] at cs
  have bound : 4*L*(∑ n ∈ I, D n) ≤ N^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le (N^2))
    calc
      _ = 16*L^2*(∑ n ∈ I, D n)^2 := by ring
      _ ≤ 16*L^2*(N*∑ i ∈ I, (D i)^2) := Nat.mul_le_mul_left _ cs
      _ = N*(16*L^2*(∑ i ∈ I, (D i)^2)) := by ring
      _ ≤ N*N^3 := Nat.mul_le_mul_left N cost
      _ = (N^2)^2 := by ring
  have tri (m : ℕ) : 2 * (∑ i ∈ Icc 1 m, i) = m*(m+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega),mul_add,ih];ring
  have lin := sum_le_sum (s := I) (f := A094870) (g := fun n => n + 1 + D n)
    (fun n _ => by unfold D; omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sz,mul_one] at lin
  have t : 2 * (∑ i ∈ I, i) = N*(N+1) := tri N
  change L * (2 * ∑ i ∈ I, A094870 i) ≤ _
  nlinarith [Nat.mul_le_mul_left (2*L) lin, congrArg (L*·) t, Nat.mul_le_mul_right N big]

end OMA.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
