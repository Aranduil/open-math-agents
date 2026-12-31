import OMAStatements.S_oeis_a203292
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

-- Use the original bijection into pairs having the same sum.

open Finset

open OMA.S_oeis_a203292

set_option maxHeartbeats 2800000 in
private lemma mem {n : ℕ} {x y z t : ℤ} :
    (x,y,z,t) ∈ arrays n ↔
    (x = -t ∧ y = 0 ∧ z = 0 ∧ 0 ≤ t ∧ t ≤ n) ∨
    (-(n : ℤ) ≤ x ∧ x ≤ y ∧ y < 0 ∧ 0 < z ∧ z ≤ t ∧ t ≤ n ∧ x+y+z+t=0) := by
  simp only [arrays,mem_filter,mem_product,mem_Icc,good,positiveCount,negativeCount]
  split_ifs <;> omega

private def pairChoices (n s : ℕ) : Finset ℕ := Icc (max 1 (s - n)) (s / 2)

private abbrev Params := ℕ ⊕ (Σ _ : ℕ, ℕ × ℕ)

private def build : Params → Quad
  | .inl u => (-(u : ℤ),0,0,u)
  | .inr ⟨s,x,y⟩ => ((x : ℤ)-s,-(x : ℤ),y,(s : ℤ)-y)

private def params (n : ℕ) := (range (n+1)).disjSum
  ((range (n+2+(n+1))).sigma fun s => pairChoices n s ×ˢ pairChoices n s)

set_option maxHeartbeats 1500000 in
private theorem cardinal (n : ℕ) :
    a n = 1 + n + ∑ s ∈ range (n+2+(n+1)), (pairChoices n s).card ^ 2 := by
  have h : (params n).card = (arrays n).card := by
    apply card_bij (fun p _ => build p)
    · rintro (u|⟨s,x,y⟩) h <;> simp [params,pairChoices,build,mem] at h ⊢ <;> omega
    · rintro (u|⟨s,x,y⟩) h (v|⟨r,a,b⟩) g e <;>
        simp [params,pairChoices,build] at h g e ⊢ <;> omega
    · rintro ⟨x,y,z,t⟩ h
      rcases mem.mp h with h|h
      · refine ⟨.inl t.toNat,?_,?_⟩ <;> simp [params,build] <;> omega
      · refine ⟨.inr ⟨(z+t).toNat,(-y).toNat,z.toNat⟩,?_,?_⟩ <;>
          simp [params,pairChoices,build] <;> omega
  rw [a,← h]
  simp [params,card_sigma,pow_two,add_comm]

-- Pad the range with the empty outer fibers. Splitting at n+2
-- makes the upper half the exact reverse of the lower one.
def squares (n : ℕ) := ∑ s ∈ range (n+1), (s/2)^2

lemma count_formula (n : ℕ) : a n = 1+n+((n+1)/2)^2+2*squares n := by
  have l : ∑ s ∈ range (n+2), (pairChoices n s).card^2 = squares (n+1) := by
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    rw [pairChoices,Nat.card_Icc,max_eq_left (by omega : s-n ≤ 1)]
    congr 1 <;> omega
  have r : ∑ k ∈ range (n+1), (pairChoices n (n+2+k)).card^2 = squares n := by
    rw [squares,← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [pairChoices,Nat.card_Icc]
    congr 1 <;> omega
  rw [cardinal,sum_range_add,l,r,squares,squares,sum_range_succ _ (n+1)]
  omega

private theorem squares_succ (n : ℕ) : squares (n+1) = squares n + ((n+1)/2)^2 := by
  exact sum_range_succ _ (n+1)

private theorem squares_parity (m : ℕ) :
    3 * squares (2*m) = 2*m^3+m ∧ 3 * squares (2*m+1) = 2*m^3+3*m^2+m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have he : squares (2*(m+1)) = squares (2*m+1) + (m+1)^2 := by
      have h := squares_succ (2*m+1)
      rw [show (2*m+1+1)/2 = m+1 by omega, show 2*m+1+1 = 2*(m+1) by omega] at h
      exact h
    have ho : squares (2*(m+1)+1) = squares (2*(m+1)) + (m+1)^2 := by
      rw [squares_succ, show (2*(m+1)+1)/2 = m+1 by omega]
    constructor
    · rw [he, Nat.mul_add, ih.2]
      ring
    · rw [ho, he, Nat.mul_add, Nat.mul_add, ih.2]
      ring

theorem closed_even (n : ℕ) (hn : 1 ≤ n) (h : n % 2 = 0) :
    24 * a n = 24 + 32*n + 6*n^2 + 4*n^3 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = 2*m := ⟨n/2, by omega⟩
  rw [count_formula _, show (2*m+1)/2 = m by omega]
  calc
    _ = 24 + 48*m + 24*m^2 + 16*(3*squares (2*m)) := by ring
    _ = _ := by rw [(squares_parity m).1]; ring

theorem closed_odd (n : ℕ) (hn : 1 ≤ n) (h : n % 2 = 1) :
    24 * a n = 30 + 32*n + 6*n^2 + 4*n^3 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
  rw [count_formula _, show (2*m+1+1)/2 = m+1 by omega]
  calc
    _ = 24*(1+(2*m+1)+(m+1)^2) + 16*(3*squares (2*m+1)) := by ring
    _ = _ := by rw [(squares_parity m).2]; ring

private theorem closed_scaled (n : ℕ) (hn : 1 ≤ n) :
    (24 : ℤ) * a n = (if n % 2 = 0 then 24 else 30) + 32*(n : ℤ) +
      6*(n : ℤ)^2 + 4*(n : ℤ)^3 := by
  by_cases he : n % 2 = 0
  · rw [if_pos he]
    exact_mod_cast closed_even n hn he
  · rw [if_neg he]
    exact_mod_cast closed_odd n hn (by omega)

theorem linear_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (a (n+5) : ℤ) - 3*a (n+4) + 2*a (n+3) + 2*a (n+2) - 3*a (n+1) + a n = 0 := by
  have h : (24 : ℤ)*a (n+5) - 3*(24*a (n+4)) + 2*(24*a (n+3)) + 2*(24*a (n+2)) -
      3*(24*a (n+1)) + 24*a n = 0 := by
    by_cases he : n%2=0 <;>
      simp (disch := omega) only [closed_scaled,if_pos,if_neg] <;> push_cast <;> ring
  omega

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a203292.main := by
  refine ⟨closed_even,closed_odd,?_⟩
  have h1 := closed_scaled 1 (by decide)
  have h2 := closed_scaled 2 (by decide)
  have h3 := closed_scaled 3 (by decide)
  have h4 := closed_scaled 4 (by decide)
  have h5 := closed_scaled 5 (by decide)
  norm_num at h1 h2 h3 h4 h5
  rw [mul_comm _ (mk seriesCoeff)]
  ext (_|_|_|_|_|_|m) <;>
    simp [seriesCoeff,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
      coeff_succ_mul_X,coeff_X,coeff_mul_C,-eq_intCast,← map_ofNat C] <;> try omega
  have h := linear_recurrence (m+1) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h ⊢
  omega
