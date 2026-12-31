import OMAReductions.R_sync_rank_conjecture_R2_H2_R1_H2_R2

-- Credit: @iKzN with OpenAI Codex
-- Source: https://arxiv.org/abs/2511.09703 (rank conjecture)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401520
-- The short-image budget and the stable case are due to @Cube-Oakley.

/-
For a fixed kernel, let d be its smallest class size, r the class count,
l the number of larger classes, and e = n - dr. Route each large class
to a d-class within l letters. Until some d-class loses a point, a
zero-sum test on the target interpolates d-1 coordinates on the source.
The remaining dimension is at most e+l. Together with the routing cost
this gives a test at length 1+e+2l. No upper bound on class sizes is needed.

At d = 3, l ≤ e. Thus the regime r ≥ 23e is eliminated by the budget
in the parent. The exact inequality also applies below this threshold.
-/

open OMA.S_sync_rank_conjecture Finset
namespace OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R2_H3_R1

/-- A stable minimum kernel with a class of size d admits a short word
leaving fewer than d points in some class. Count the larger classes once
for the initial routing cost and once in the dimension estimate. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)) (d : ℕ), 2 ≤ d →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ x y, (∃ w, act δ w x = act δ w y) → act δ m x = act δ m y) →
    let I := univ.image (act δ m)
    let C := fun i => univ.filter fun x => act δ m x = i
    (∀ i ∈ I, d ≤ (C i).card) → (∃ i ∈ I, (C i).card = d) →
    let l := (I.filter fun i => d < (C i).card).card
    ∃ w : List (Fin k), w.length ≤ 1 + (n - d * rank δ m) + 2*l ∧
      ∃ i ∈ I, ((univ.image (act δ w)).filter fun x => act δ m x = i).card < d

/-- The remaining range has r < 23e, with a tighter restriction depending
on how many kernel classes have more than three elements. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m →
    3 * (rank δ m + 1) ≤ n →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    (∀ h : ℕ, 4 ≤ h → n < h * (rank δ m + 1) →
      ∀ (v : List (Fin k)) (q : Fin n),
      v.length ≤ (univ.filter fun p => act δ v p = q).card →
      ∃ u, (univ.filter fun p => act δ (u ++ v) p = q).card < h) →
    rank δ m < 23 * (n - 3 * rank δ m) →
    (n - rank δ m - n/2) * (n/2 - rank δ m) <
      (n - rank δ m - 1) * ((n - 3 * rank δ m) + 2 *
        ((univ.image (act δ m)).filter fun i => 3 < (univ.filter fun x => act δ m x = i).card).card) →
    (∀ s, rank δ s = rank δ m → ∀ v : List (Fin k),
      (n - rank δ m - 1) * (v.length - 1) ≤
        (n - rank δ m - n/2) * (n/2 - rank δ m) →
      ∀ i ∈ univ.image (act δ s),
        3 ≤ ((univ.image (act δ v)).filter fun x => act δ s x = i).card) →
    (∀ x y, (∃ w, act δ w x = act δ w y) → act δ m x = act δ m y) →
    (∀ i ∈ univ.image (act δ m), 3 ≤ (univ.filter fun x => act δ m x = i).card) →
    (∃ i ∈ univ.image (act δ m), 5 ≤ (univ.filter fun x => act δ m x = i).card) →
    ((∀ i ∈ univ.image (act δ m), 4 ≤ (univ.filter fun x => act δ m x = i).card) ∨
      ∃ i ∈ univ.image (act δ m), 6 ≤ (univ.filter fun x => act δ m x = i).card) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

lemma linear_range (n r l : ℕ) (r2 : 2 ≤ r) (above : 3*(r+1) ≤ n)
    (le : l ≤ n - 3*r)
    (strict : (n-r-n/2)*(n/2-r) < (n-r-1)*((n-3*r)+2*l)) :
    r < 23*(n-3*r) := by
  let e := n-3*r
  let a := n-r-n/2
  let b := n/2-r
  have ep : 3 ≤ e := by unfold e; omega
  have sum : a+b = r+e := by unfold a b e; omega
  have bal : a = b ∨ a = b+1 := by unfold a b; omega
  have round : (r+e)^2 ≤ 4*(a*b)+1 := by
    rw [← sum]
    rcases bal with h|h <;> rw [h] <;> nlinarith
  have upper : a*b < (2*r+e)*(3*e) :=
    strict.trans_le (Nat.mul_le_mul (by unfold e; omega) (by unfold e; omega))
  change r < 23*e
  by_contra! h
  have extra := Nat.mul_le_mul_right (r+e) h
  nlinarith [Nat.mul_le_mul ep ep]

lemma no_triple (n r l : ℕ) (r2 : 2 ≤ r) (large : 4*r ≤ n) :
    (n-r-n/2)*(n/2-r) < (n-r-1)*((n-3*r)+2*l) := by
  have b : n/2-r ≤ n-3*r := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show n-r-n/2 ≤ n-3*r by omega) b)
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show n-3*r < n-r-1 by omega)
       (by omega)) (Nat.mul_le_mul_left _ (by omega)))

theorem main : H1 → H2 → OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R2.H3 := by
  intro test rest n k δ m hm r2 above hc hit miss ob _ many fixed low tall branch
  let I := univ.image (act δ m)
  let C := fun i => univ.filter fun x => act δ m x = i
  let r := rank δ m
  let l := (I.filter fun i => 3 < (C i).card).card
  have tot : (∑ i ∈ I, (C i).card) = n :=
    (card_eq_sum_card_image (act δ m) univ).symm.trans (card_fin _)
  have excess : l ≤ n - 3*r := by
    have le : (∑ i ∈ I, (3 + if 3 < (C i).card then 1 else 0 : ℕ)) ≤
        ∑ i ∈ I, (C i).card := by
      apply sum_le_sum
      intro i hi
      have h : 3 ≤ (C i).card := low i hi
      split <;> omega
    rw [tot,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_boole] at le
    change r*3+l ≤ n at le
    omega
  have strict : (n-r-n/2)*(n/2-r) < (n-r-1)*((n-3*r)+2*l) := by
    by_cases tri : ∃ i ∈ I, (C i).card = 3
    · obtain ⟨w,len,i,hi,lt⟩ := test n k δ m 3 (by decide) hc fixed low tri
      change w.length ≤ 1 + (n-3*r) + 2*l at len
      by_contra! h
      exact (not_lt_of_ge (many m rfl w ((Nat.mul_le_mul_left _ (show w.length-1 ≤
        n-3*r+2*l by omega)).trans h) i hi)) lt
    apply no_triple n r l r2
    have ge : (∑ _i ∈ I, (4:ℕ)) ≤ ∑ i ∈ I, (C i).card := by
      apply sum_le_sum
      intro i hi
      have h : 3 ≤ (C i).card := low i hi
      have ne : (C i).card ≠ 3 := fun e => tri ⟨i,hi,e⟩
      omega
    rw [tot,sum_const,Nat.nsmul_eq_mul,mul_comm] at ge
    exact ge
  exact rest n k δ m hm r2 above hc hit miss ob (linear_range n r l r2 above excess strict)
    strict many fixed low tall branch

end OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R2_H3_R1
