import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R2
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R2.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R2.H2
-- Credit: @Zihanbubu

/-!
# Complementary powers and an averaged defect, H2 of #407698

Write h(j) for one plus the Hodge rank of the 2j-th power. The
constant keeps even zero ranks harmless. H1 is motivated by the
log convexity of even moments. H2 is a one-scale comparison (for
example h(j) of order B^j times a fixed power of j has this property).
H3 concerns a convolution at a single total tensor degree, with
no individual good indices or density requirement.

Multiplying ranks in complementary degrees flattens the exponential
weight. We prove that local log convexity bounds every product by
the endpoint product and below by the central square. A deficit
count with these weights then gives unweighted upper density.
All three estimates are conditional. Original problem #36594.
-/

open OMA.S_wp_hodge_conjecture
open Module Submodule
noncomputable section
private lemma compareSides (h : ℕ → ℕ) (pos : ∀ j, 0 < h j)
    (convex : ∀ j, 0 < j → h (j+1)^2 ≤ h j * h (j+2))
    {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    h (i+1) * h j ≤ h i * h (j+1) := by
  induction j, hij using Nat.le_induction with
  | base => rw [mul_comm]
  | succ j hj ih =>
    apply Nat.le_of_mul_le_mul_right _ (pos j)
    calc
      _ = h (i+1) * h j * h (j+1) := by ring
      _ ≤ (h i * h (j+1)) * h (j+1) := Nat.mul_le_mul_right _ ih
      _ = h i * (h (j+1))^2 := by ring
      _ ≤ h i * (h j * h (j+2)) :=
        Nat.mul_le_mul_left _ (convex j (hi.trans_le hj))
      _ = h i * h (j+1+1) * h j := by ring

private lemma flatWindow (h : ℕ → ℕ) (pos : ∀ j, 0 < h j)
    (convex : ∀ j, 0 < j → h (j+1)^2 ≤ h j * h (j+2))
    {n j : ℕ} (hn : 0 < n) (hj : j ∈ Finset.Icc n (3*n)) :
    h (2*n)^2 ≤ h j * h (4*n-j) ∧ h j * h (4*n-j) ≤ h n * h (3*n) := by
  rw [Finset.mem_Icc] at hj
  let w := fun k => h (2*n-k)*h (2*n+k)
  have mono (a b : ℕ) (ab : a ≤ b) (bn : b ≤ n) : w a ≤ w b := by
    induction b, ab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih =>
      apply (ih (by omega)).trans
      have r := compareSides h pos convex (i:=2*n-(b+1)) (j:=2*n+b) (by omega) (by omega)
      rw [show 2*n-(b+1)+1 = 2*n-b by omega] at r
      exact r
  obtain ⟨k,hk,eq⟩ : ∃ k ≤ n, h j * h (4*n-j) = w k := by
    by_cases he : j ≤ 2*n
    · refine ⟨2*n-j, by omega, ?_⟩
      unfold w
      rw [show 2*n-(2*n-j)=j by omega, show 2*n+(2*n-j)=4*n-j by omega]
    · refine ⟨j-2*n, by omega, ?_⟩
      unfold w
      rw [show 2*n-(j-2*n)=4*n-j by omega, show 2*n+(j-2*n)=j by omega, mul_comm]
  rw [eq]
  constructor
  · simpa only [w, Nat.sub_zero, Nat.add_zero, pow_two] using mono 0 k (by omega) hk
  · simpa only [w, show 2*n-n=n by omega, show 2*n+n=3*n by omega] using mono k n hk le_rfl


private lemma readMass (p : ℕ → ℕ × ℕ) (C : ℕ)
    (h : ℕ → ℕ) (he : ∀ j, h j = (p (2*j)).1 + 1)
    (convex : ∀ j, 0 < j → h (j+1)^2 ≤ h j * h (j+2))
    (scale : ∀ n, 0 < n → h n * h (3*n) ≤ C * h (2*n)^2)
    (avg : ∀ N : ℕ, ∃ n ≥ N,
      8 * (∑ j ∈ Finset.Icc n (3*n), ((p (2*j)).1 - (p (2*j)).2) * h (4*n-j)) ≤
        ∑ j ∈ Finset.Icc n (3*n), h j * h (4*n-j)) :
    ∃ c : ℕ, 0 < c ∧ ∀ M : ℕ, ∃ r : ℕ, 0 < r ∧
      r ≤ ((Finset.range (c*r)).filter fun j =>
        M ≤ j ∧ (p j).1 ≤ (j+1).sqrt.sqrt * (2*(p j).2 - (p j).1)).card := by
  refine ⟨24*C+1, by omega, ?_⟩
  intro M
  obtain ⟨n,hn,sum⟩ := avg (M+81)
  have np : 0 < n := by omega
  have pos (j) : 0 < h j := by rw [he]; omega
  let w (j) := h j * h (4*n-j)
  let loss (j) := ((p (2*j)).1 - (p (2*j)).2) * h (4*n-j)
  let good (j : ℕ) := (p j).1 ≤ (j+1).sqrt.sqrt * (2*(p j).2 - (p j).1)
  letI gd (j) : Decidable (good j) := Nat.decLe _ _
  let A := Finset.Icc n (3*n)
  let G := A.filter fun j => good (2*j)
  let b := h (2*n)^2
  have pb : 0 < b := pow_pos (pos _) _
  have comp (j) (hj : j ∈ A) : b ≤ w j ∧ w j ≤ C*b :=
    ⟨(flatWindow h pos convex np hj).1, (flatWindow h pos convex np hj).2.trans (scale n np)⟩
  have control (j) (hj : j ∈ A) : w j ≤ 6 * loss j + if good (2*j) then C*b else 0 := by
    by_cases g : good (2*j)
    · rw [if_pos g]
      exact (comp j hj).2.trans (Nat.le_add_left _ _)
    rw [if_neg g, Nat.add_zero]
    have lo : n ≤ j := (Finset.mem_Icc.mp hj).1
    have sq : 3 ≤ (2*j+1).sqrt.sqrt := by
      rw [Nat.le_sqrt, Nat.le_sqrt]
      omega
    have bad : 3 * (2*(p (2*j)).2 - (p (2*j)).1) < (p (2*j)).1 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ sq) (lt_of_not_ge g)
    have bound : h j ≤ 6 * ((p (2*j)).1 - (p (2*j)).2) := by rw [he]; omega
    unfold w loss
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ bound
  have upper : (∑ j ∈ A, w j) ≤ 6 * (∑ j ∈ A, loss j) + G.card*(C*b) := by
    have s := Finset.sum_le_sum control
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul] at s
    exact s
  have lower : n*b ≤ ∑ j ∈ A, w j := by
    calc
      _ ≤ A.card*b := Nat.mul_le_mul_right _ (by simp only [A, Nat.card_Icc]; omega)
      _ = ∑ _ ∈ A, b := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj => (comp j hj).1
  change 8 * (∑ j ∈ A, loss j) ≤ ∑ j ∈ A, w j at sum
  have enough : n ≤ 4*C*G.card := by
    apply Nat.le_of_mul_le_mul_right _ pb
    rw [show 4*C*G.card*b = 4*(G.card*(C*b)) by ring]
    omega
  have pp : 0 < G.card := by
    by_contra! ng
    rw [show G.card=0 by omega, mul_zero] at enough
    omega
  refine ⟨G.card,pp,?_⟩
  apply Finset.card_le_card_of_injOn (fun j => 2*j)
  · intro j hj
    obtain ⟨ha,hg⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_Icc.mp ha
    apply Finset.mem_filter.mpr
    dsimp only
    refine ⟨Finset.mem_range.mpr ?_, by omega, hg⟩
    rw [show (24*C+1)*G.card = 6*(4*C*G.card) + G.card by ring]
    omega
  · intro i _ j _ eq
    dsimp at eq
    omega



namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
      let size := fun (N D : ℕ) (Y : Set (HSpace N)) =>
        let f := fun k : ℕ =>
          let S := HSpace N
          let C := Submodule.span ℚ {c : Chain (2*k) S | ∃ s, (∀ t, s t ∈ Y) ∧
            c = boundary (2*k) (Finsupp.single s 1)}
          let B := Submodule.span ℚ {c : Chain (2*k) S | ∃ Z ⊆ Y,
            SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
          let Z := Submodule.span ℚ {c : Chain (2*k) S |
            ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
          let W := (Z ⊓ ⨅ ω : {ω // OffDiagonalTest Y D k ω},
            LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))).map C.mkQ
          (finrank ℚ W, finrank ℚ ↥(W ⊓ B.map C.mkQ))
        ∑ k ∈ Finset.range (D+1), f k
      let p := fun m : ℕ => if m=1 then size n d X else
        let N := (n+1)^m-1
        let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) :=
          (Fintype.equivFinOfCardEq (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm
        size N (m*d) {y | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
          ∀ i j, y (i,j) = ∏ r, x r (e i r,e j r)}
      let h := fun j => (p (2*j)).1 + 1
      ∀ j : ℕ, 0 < j → h (j+1) ^ 2 ≤ h j * h (j+2)

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
      let size := fun (N D : ℕ) (Y : Set (HSpace N)) =>
        let f := fun k : ℕ =>
          let S := HSpace N
          let C := Submodule.span ℚ {c : Chain (2*k) S | ∃ s, (∀ t, s t ∈ Y) ∧
            c = boundary (2*k) (Finsupp.single s 1)}
          let B := Submodule.span ℚ {c : Chain (2*k) S | ∃ Z ⊆ Y,
            SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
          let Z := Submodule.span ℚ {c : Chain (2*k) S |
            ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
          let W := (Z ⊓ ⨅ ω : {ω // OffDiagonalTest Y D k ω},
            LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))).map C.mkQ
          (finrank ℚ W, finrank ℚ ↥(W ⊓ B.map C.mkQ))
        ∑ k ∈ Finset.range (D+1), f k
      let p := fun m : ℕ => if m=1 then size n d X else
        let N := (n+1)^m-1
        let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) :=
          (Fintype.equivFinOfCardEq (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm
        size N (m*d) {y | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
          ∀ i j, y (i,j) = ∏ r, x r (e i r,e j r)}
      let h := fun j => (p (2*j)).1 + 1
      ∃ C : ℕ, ∀ n : ℕ, 0 < n → h n * h (3*n) ≤ C * h (2*n)^2

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
      let size := fun (N D : ℕ) (Y : Set (HSpace N)) =>
        let f := fun k : ℕ =>
          let S := HSpace N
          let C := Submodule.span ℚ {c : Chain (2*k) S | ∃ s, (∀ t, s t ∈ Y) ∧
            c = boundary (2*k) (Finsupp.single s 1)}
          let B := Submodule.span ℚ {c : Chain (2*k) S | ∃ Z ⊆ Y,
            SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
          let Z := Submodule.span ℚ {c : Chain (2*k) S |
            ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
          let W := (Z ⊓ ⨅ ω : {ω // OffDiagonalTest Y D k ω},
            LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))).map C.mkQ
          (finrank ℚ W, finrank ℚ ↥(W ⊓ B.map C.mkQ))
        ∑ k ∈ Finset.range (D+1), f k
      let p := fun m : ℕ => if m=1 then size n d X else
        let N := (n+1)^m-1
        let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) :=
          (Fintype.equivFinOfCardEq (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm
        size N (m*d) {y | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
          ∀ i j, y (i,j) = ∏ r, x r (e i r,e j r)}
      let h := fun j => (p (2*j)).1 + 1
      ∀ N : ℕ, ∃ n ≥ N,
        8 * (∑ j ∈ Finset.Icc n (3*n), ((p (2*j)).1 - (p (2*j)).2) * h (4*n-j)) ≤
          ∑ j ∈ Finset.Icc n (3*n), h j * h (4*n-j)

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R2.H2 := by
  intro moments dilation mass n d X hx
  obtain ⟨C,scale⟩ := dilation n d X hx
  exact readMass _ C _ (fun _ => rfl) (moments n d X hx) scale (mass n d X hx)


end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R2_H2_R1
