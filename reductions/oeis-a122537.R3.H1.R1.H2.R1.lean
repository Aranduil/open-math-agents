import OMAReductions.R_oeis_a122537_R3_H1_R1
import Mathlib

-- Reduction oeis-a122537.R3.H1.R1.H2.R1 of step oeis-a122537.R3.H1.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a122537_R3_H1_R1_H2_R1


/-!
# Two-slot incidence in the old pair sumset

Source: https://oeis.org/A122537. Use nextSpec and headDominates from
@jgsuresh's R3 (following @Ethant35 and @manolosake) and the slope
identity used in our parent #402172. The old sumset allows equal summands.

Before selecting row i, test i*q and i*(q+1) in that sumset, q being
the preceding quotient. H1 controls only the *second* slot. H2 bounds
the excess of the joint count over the product model. On the right
we count first-slot hits only where q <= i: there cannot then be an
earlier admissible multiple. No global bound on q is assumed.

For m rows the allowance is floor(m/28) for m >= 252, with a finite
prefix correction. Both estimates are open. They were motivated by
finite experiments; no estimate for all prefixes follows from those.
-/
open OMA.S_oeis_a122537 Finset
open OMA.R_oeis_a122537_R3 (nextSpec headDominates)
open scoped Classical

private def hit (j i : ℕ) : Prop :=
  ∃ x ∈ terms (i-2), ∃ y ∈ terms (i-2), i * (a (i-1) / (i-1) + j) = x + y

-- The multiple on the new row is strictly past the preceding entry.
private lemma forced (i : ℕ) (hi : 11 ≤ i) :
    (a (i-1) / (i-1) ≤ i ∧ hit 0 i →
       1 ≤ a i / i - a (i-1) / (i-1)) ∧
    (2 ≤ a i / i - a (i-1) / (i-1) → hit 0 i ∧ hit 1 i) := by
  let q := a (i-1) / (i-1)
  let r := a i / i
  let P := terms (i-2)
  have head : a (i-1) = P.headD 0 := by
    unfold P a
    rw [Nat.sub_sub]
  have prev : (i-1)*q = a (i-1) := by
    apply Nat.mul_div_cancel'
    obtain ⟨k,hk⟩ : ∃ k, i-1 = k+2 := ⟨i-3,by omega⟩
    rw [hk]
    exact (nextSpec (k+2) (by omega) (terms k) (headDominates k)).2.1
  have pos : 0 < a (i-1) := by
    obtain ⟨k,hk⟩ : ∃ k, i-1 = k+2 := ⟨i-3,by omega⟩
    rw [hk]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (nextSpec (k+2) (by omega) (terms k) (headDominates k)).1
  have qp : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.mul_zero] at prev
    omega
  have eq : i*q = a (i-1)+q := by
    rw [← prev]
    rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left q (by omega : 0 < i))]
  have pick : a i = OMA.S_oeis_a122537.next i P := by
    obtain ⟨k,hk⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
    unfold P
    rw [hk]
    rfl
  have spec := nextSpec i (by omega) P (headDominates _)
  rw [← pick, ← head] at spec
  have cur : i*r = a i := Nat.mul_div_cancel' spec.2.1
  change (_ → 1 ≤ r-q) ∧ (2 ≤ r-q → _)
  constructor
  · rintro ⟨small,x,hx,y,hy,hxy⟩
    change q ≤ i at small
    change i * (q+0) = x+y at hxy
    rw [Nat.add_zero] at hxy
    have ne : r ≠ q := by
      intro e
      exact spec.2.2.1 x hx y hy (cur.symm.trans (by rw [e,hxy]))
    by_contra! h
    have u := Nat.mul_le_mul_left i (show r+1 ≤ q by omega)
    rw [Nat.mul_add,Nat.mul_one] at u
    have inc := spec.1
    omega
  · intro big
    have aux (j : ℕ) (hj : j ≤ 1) : hit j i := by
      have upper := Nat.mul_lt_mul_of_pos_left (show q+j < r by omega) (show 0 < i by omega)
      rw [cur] at upper
      have low : P.headD 0 < i*(q+j) := by
        rw [← head,Nat.mul_add,eq]
        omega
      by_contra hn
      have cap : a i ≤ i*(q+j) := by
        rw [pick]
        apply Nat.sInf_le
        refine ⟨low,dvd_mul_right _ _,?_⟩
        exact fun x hx y hy he => hn ⟨x,hx,y,hy,he⟩
      omega
    exact ⟨aux 0 (by decide),aux 1 (by decide)⟩

def H1 : Prop :=
  ∀ m : ℕ, let b := max (m/28) (min 9 (m/7))
           let Y := (Ico 11 (m+11)).filter fun i =>
             ∃ x ∈ terms (i-2), ∃ y ∈ terms (i-2), i * (a (i-1) / (i-1) + 1) = x + y
           2 * (Y.card + b) ≤ m

def H2 : Prop :=
  ∀ m : ℕ, let b := max (m/28) (min 9 (m/7))
           let S := fun j : ℕ => (Ico 11 (m+11)).filter fun i =>
             ∃ x ∈ terms (i-2), ∃ y ∈ terms (i-2), i * (a (i-1) / (i-1) + j) = x + y
           let X := (S 0).filter fun i => a (i-1) / (i-1) ≤ i
           m * (S 0 ∩ S 1).card ≤ X.card * ((S 1).card + b)

theorem main : H1 → H2 → OMA.R_oeis_a122537_R3_H1_R1.H2 := by
  intro marginal joint n hn
  let D (i : ℕ) := a i / i - a (i-1) / (i-1)
  obtain ⟨m,rfl⟩ : ∃ m, n = m+10 := ⟨n-10,by omega⟩
  by_cases h : m = 0
  · subst m; simp
  let T := Ico 11 (m+11)
  let X := (Ico 11 (m+11)).filter fun i =>
    ∃ x ∈ terms (i-2), ∃ y ∈ terms (i-2), i * (a (i-1) / (i-1) + 0) = x + y
  let Y := (Ico 11 (m+11)).filter fun i =>
    ∃ x ∈ terms (i-2), ∃ y ∈ terms (i-2), i * (a (i-1) / (i-1) + 1) = x + y
  let A := X.filter fun i => a (i-1) / (i-1) ≤ i
  let b := max (m/28) (min 9 (m/7))
  have ma : 2 * (Y.card + b) ≤ m := marginal m
  have jo : m * (X ∩ Y).card ≤ A.card * (Y.card + b) := joint m
  have big : (T.filter fun i => 2 ≤ D i) ⊆ X ∩ Y := by
    intro i hi
    obtain ⟨hi,di⟩ := mem_filter.mp hi
    obtain ⟨hx,hy⟩ := (forced i (mem_Ico.mp hi).1).2 di
    simp only [X,Y,mem_inter,mem_filter]
    exact ⟨⟨hi,hx⟩,hi,hy⟩
  have up : A ⊆ T.filter fun i => 1 ≤ D i := by
    intro i hi
    simp only [A,X,mem_filter] at hi
    obtain ⟨⟨ht,hx⟩,lo⟩ := hi
    exact mem_filter.mpr ⟨ht,(forced i (mem_Ico.mp ht).1).1 ⟨lo,hx⟩⟩
  have ratio : 2 * (X ∩ Y).card ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
    calc
      _ = 2 * (m * (X ∩ Y).card) := by ring
      _ ≤ 2 * (A.card * (Y.card + b)) := Nat.mul_le_mul_left 2 jo
      _ = A.card * (2 * (Y.card + b)) := by ring
      _ ≤ A.card * m := Nat.mul_le_mul_left _ ma
      _ = _ := Nat.mul_comm _ _
  exact (Nat.mul_le_mul_left 2 (card_le_card big)).trans (ratio.trans (card_le_card up))

end OMA.R_oeis_a122537_R3_H1_R1_H2_R1
