import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R2 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1
-- Credit: @Zihanbubu

/-!
A sparse margin criterion for the proportion test of @William7743.
The problem is by @Hennyrick with preceding steps by @zxcipo753 and
@Falcury. Compare the uniform eventual bound obtained conditionally
in #399891. Here the margin above one half may decay, and it only
needs to hold on a set of powers of positive upper density.

The first input controls just total ranks. The second compares
two spaces on the SAME power, with no adjacent rank in its test.
Both are open geometric inputs. We prove the selection argument.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R2

open OMA.S_wp_hodge_conjecture Set Module
open scoped Classical BigOperators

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
    ∃ C : ℕ, ∀ m : ℕ, 0 < m →
      0 < (p m).1 ∧ (p m).1 ≤ (p (m+1)).1 ∧ (p m).1 ≤ C^m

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
    ∃ c : ℕ, 0 < c ∧ ∀ M : ℕ, ∃ r : ℕ, 0 < r ∧
      r ≤ ((Finset.range (c*r)).filter fun j =>
        M ≤ j ∧ (p j).1 ≤ (j+1).sqrt.sqrt * (2*(p j).2 - (p j).1)).card

/-- Failure at good indices forces a fixed arbitrarily large jump
at each of them, incompatible with their frequency. -/
lemma sparseJump (p : ℕ → ℕ × ℕ)
    (growth : ∃ C : ℕ, ∀ m : ℕ, 0 < m →
      0 < (p m).1 ∧ (p m).1 ≤ (p (m+1)).1 ∧ (p m).1 ≤ C^m)
    (dense : ∃ c : ℕ, 0 < c ∧ ∀ M : ℕ, ∃ r : ℕ, 0 < r ∧
      r ≤ ((Finset.range (c*r)).filter fun j =>
        M ≤ j ∧ (p j).1 ≤ (j+1).sqrt.sqrt * (2*(p j).2 - (p j).1)).card) :
    ∃ m, 0 < m ∧ 0 < (p m).1 ∧ (p m).1 < 2*(p m).2 ∧
      (p (m+1)).1 * (p m).1 < 2*(m+1)*(2*(p m).2 - (p m).1)^2 := by
  obtain ⟨C,hC⟩ := growth
  obtain ⟨c,hc,hd⟩ := dense
  let K := C^c + 1
  let M := K^2 + 1
  let good := fun j : ℕ => M ≤ j ∧
    (p j).1 ≤ (j+1).sqrt.sqrt * (2*(p j).2 - (p j).1)
  obtain ⟨r,hr,hcount⟩ := hd M
  have hK : 0 < K := Nat.succ_pos _
  have hM : 0 < M := Nat.succ_pos _
  by_contra hn
  have jump (j : ℕ) (hj : good j) : (p j).1 * K ≤ (p (j+1)).1 := by
    have jp := hM.trans_le hj.1
    have hp := (hC j jp).1
    let g := 2*(p j).2 - (p j).1
    have hgap : (p j).1 < 2*(p j).2 := by
      by_contra h
      have hz := hj.2
      rw [Nat.sub_eq_zero_of_le (le_of_not_gt h), mul_zero] at hz
      exact (not_le_of_gt hp) hz
    have big : 2*(j+1)*g^2 ≤ (p (j+1)).1 * (p j).1 :=
      le_of_not_gt fun h => hn ⟨j,jp,hp,hgap,h⟩
    have hk : K ≤ (j+1).sqrt := Nat.le_sqrt'.mpr (by
      have := hj.1
      unfold M at this
      omega)
    have hb : K * (j+1).sqrt.sqrt^2 ≤ j+1 := calc
      _ ≤ (j+1).sqrt * (j+1).sqrt := Nat.mul_le_mul hk (Nat.le_sqrt'.mp le_rfl)
      _ ≤ j+1 := Nat.le_sqrt.mp le_rfl
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = K * (p j).1^2 := by ring
      _ ≤ K * ((j+1).sqrt.sqrt * g)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj.2 _)
      _ = K * (j+1).sqrt.sqrt^2 * g^2 := by rw [mul_pow, mul_assoc]
      _ ≤ 2*(j+1)*g^2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := big
  have acc (m : ℕ) (hm : 0 < m) :
      K ^ ((Finset.range m).filter good).card ≤ (p m).1 := by
    induction m with
    | zero => omega
    | succ j ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hj : good j
      · have jp := hM.trans_le hj.1
        rw [if_pos hj, Finset.card_insert_of_notMem (by simp), pow_succ]
        exact (Nat.mul_le_mul_right K (ih jp)).trans (jump j hj)
      · rw [if_neg hj]
        by_cases h : j = 0
        · subst j
          simpa using (show 1 ≤ (p 1).1 from (hC 1 (by decide)).1)
        · exact (ih (Nat.pos_of_ne_zero h)).trans (hC j (Nat.pos_of_ne_zero h)).2.1
  have hcr := Nat.mul_pos hc hr
  have hbad : K^r ≤ C^(c*r) :=
    (Nat.pow_le_pow_right hK hcount).trans ((acc _ hcr).trans (hC _ hcr).2.2)
  rw [pow_mul] at hbad
  exact (not_le_of_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self (C^c)) hr.ne')) hbad

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1.H1 := by
  intro g f
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1.H1
  intro n d X hx size p
  exact sparseJump p (g n d X hx) (f n d X hx)

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R2
