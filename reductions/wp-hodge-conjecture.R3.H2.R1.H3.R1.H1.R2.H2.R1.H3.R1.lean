import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R2_H2_R1
import Mathlib

/-!
# From reflected convolutions to single moments
Credit: @Zihanbubu. The ranks are those in #414167. H1 is a
concentration bound for the total rank after tilting at 4m, motivated
by the convexity and dilation estimates in #417025 and #417768
(@kimihiro64). H2 only concerns one tensor degree at a time under
the sum. It asks for vanishing relative tilted mass along a subsequence.
Both are hypotheses here.

To remove the reflection, average over n in [2m,3m]. Every term of
the defect convolution gives a distinct pair in the large square.
The rank convolution contains the whole smaller square on the
progression of step four, via (a,b) ↦ (a+b,4a). H1 controls the cost
of shrinking. The tilt cancels exactly on each reflected row.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1
open OMA.S_wp_hodge_conjecture Module Submodule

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
      let q := fun m : ℕ => (h (4*m) : ℝ) / (h (4*m+1) : ℝ)
      let u := fun m j : ℕ => (h j : ℝ) * (q m)^j
      ∃ C' : ℝ, 1 ≤ C' ∧ ∀ m > 0, (∑ j ∈ Finset.Icc (2*m) (9*m), u m j) ≤
        C' * ∑ j ∈ Finset.Icc m (m+m/2), u m (4*j)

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
      let q := fun m : ℕ => (h (4*m) : ℝ) / (h (4*m+1) : ℝ)
      let u := fun m j : ℕ => (h j : ℝ) * (q m)^j
      let a := fun j => (p (2*j)).1 - (p (2*j)).2
      ∀ L : ℝ, 0 < L → ∀ N : ℕ, ∃ m ≥ N,
        L * (∑ j ∈ Finset.Icc (2*m) (9*m), (a j : ℝ) * (q m)^j) ≤
          ∑ j ∈ Finset.Icc (2*m) (9*m), u m j

section
open Finset
namespace BlockMass

lemma compare {s t : Finset (ℕ × ℕ)} (φ : ℕ × ℕ → ℕ × ℕ) (f g : ℕ × ℕ → ℝ)
    (inside : ∀ x ∈ s, φ x ∈ t) (inj : Set.InjOn φ ↑s)
    (same : ∀ x ∈ s, f x = g (φ x)) (pos : ∀ x, 0 ≤ g x) :
    (∑ x ∈ s, f x) ≤ ∑ y ∈ t, g y := by
  calc
    _ = ∑ x ∈ s, g (φ x) := sum_congr rfl same
    _ = ∑ y ∈ s.image φ, g y := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr inside) (fun y _ _ => pos y)

lemma average (u v : ℕ → ℝ) (up : ∀ j, 0 ≤ u j) (vp : ∀ j, 0 ≤ v j)
    (m : ℕ) (C : ℝ) (cp : 1 ≤ C)
    (balanced : (∑ j ∈ Icc (2*m) (9*m), u j) ≤ C * ∑ j ∈ Icc m (m+m/2), u (4*j))
    (small : (8*C^2) * (∑ j ∈ Icc (2*m) (9*m), v j) ≤ ∑ j ∈ Icc (2*m) (9*m), u j) :
    ∃ n ≥ 2*m, 8 * (∑ j ∈ Icc n (3*n), v j * u (4*n-j)) ≤
      ∑ j ∈ Icc n (3*n), u j * u (4*n-j) := by
  let A := Icc (2*m) (9*m)
  let B := Icc m (m+m/2)
  let T := Icc (2*m) (3*m)
  let P := (T ×ˢ A).filter fun x => x.1 ≤ x.2 ∧ x.2 ≤ 3*x.1
  have mem (p : ℕ × ℕ) : p ∈ P ↔ 2*m ≤ p.1 ∧ p.1 ≤ 3*m ∧ p.1 ≤ p.2 ∧ p.2 ≤ 3*p.1 := by
    simp only [P,mem_filter,mem_product,T,A,mem_Icc]
    omega
  have rows (p : ℕ × ℕ) : p ∈ P ↔ p.1 ∈ T ∧ p.2 ∈ Icc p.1 (3*p.1) := by
    rw [mem]; simp only [T,mem_Icc]; tauto
  have upper :
      (∑ x ∈ P, v x.2 * u (4*x.1-x.2)) ≤ (∑ i ∈ A, v i) * (∑ j ∈ A, u j) := by
    rw [sum_mul_sum, ← sum_product']
    refine compare (fun x => (x.2,4*x.1-x.2)) _ _ ?_ ?_ (fun _ _ => rfl)
      (fun _ => mul_nonneg (vp _) (up _))
    · intro x hx
      rw [mem] at hx
      simp only [mem_product,A,mem_Icc]
      omega
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
      have r := (mem _).mp ha
      have s := (mem _).mp hc
      simp only [Prod.mk.injEq] at e ⊢
      dsimp at r s
      omega
  have lower :
      (∑ i ∈ B, u (4*i))^2 ≤ (∑ x ∈ P, u x.2 * u (4*x.1-x.2)) := by
    rw [pow_two,sum_mul_sum, ← sum_product']
    refine compare (fun x => (x.1+x.2,4*x.1)) _ _ ?_ ?_ ?_
      (fun _ => mul_nonneg (up _) (up _))
    · intro x hx
      simp only [mem_product,B,mem_Icc] at hx
      rw [mem]; dsimp; omega
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      omega
    · rintro ⟨a,b⟩ _
      dsimp
      rw [show 4*(a+b)-4*a=4*b by omega]
  have U : 0 ≤ ∑ j ∈ A, u j := sum_nonneg fun _ _ => up _
  have mid : 8 * ((∑ j ∈ A, v j) * ∑ j ∈ A, u j) ≤ (∑ i ∈ B, u (4*i))^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < C^2 by positivity)
    calc
      _ = ((8*C^2) * ∑ j ∈ A, v j) * ∑ j ∈ A, u j := by ring
      _ ≤ (∑ j ∈ A, u j)^2 := by rw [sq (∑ j ∈ A, u j)]; exact mul_le_mul_of_nonneg_right small U
      _ ≤ (C * ∑ i ∈ B, u (4*i))^2 := pow_le_pow_left₀ U balanced _
      _ = _ := mul_pow _ _ _
  have tot := (mul_le_mul_of_nonneg_left upper (show (0:ℝ) ≤ 8 by norm_num)).trans (mid.trans lower)
  rw [sum_finset_product P T (fun n => Icc n (3*n)) rows,
      sum_finset_product P T (fun n => Icc n (3*n)) rows, mul_sum] at tot
  by_contra! bad
  exact (not_lt.mpr tot) (sum_lt_sum_of_nonempty (show T.Nonempty from
    ⟨2*m,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩) (fun n hn => bad n (mem_Icc.mp hn).1))

lemma tilt (h a : ℕ → ℕ) (q : ℝ) (qp : 0 < q) (n : ℕ)
    (good : 8 * (∑ j ∈ Icc n (3*n), (a j * q^j) * (h (4*n-j) * q^(4*n-j))) ≤
        ∑ j ∈ Icc n (3*n), (h j * q^j) * (h (4*n-j) * q^(4*n-j))) :
    8 * (∑ j ∈ Icc n (3*n), a j * h (4*n-j)) ≤ ∑ j ∈ Icc n (3*n), h j * h (4*n-j) := by
  have row (b : ℕ → ℕ) :
      (∑ j ∈ Icc n (3*n), (b j * q^j) * (h (4*n-j) * q^(4*n-j))) =
      ((∑ j ∈ Icc n (3*n), b j * h (4*n-j) : ℕ) : ℝ) * q^(4*n) := by
    push_cast
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro j hj
    rw [mem_Icc] at hj
    rw [mul_mul_mul_comm,← pow_add,show j+(4*n-j)=4*n by omega]
  rw [row a, row h, ← mul_assoc] at good
  exact_mod_cast (le_of_mul_le_mul_right good (pow_pos qp _))

end BlockMass



end

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R2_H2_R1.H3 := by
  intro mass defect n d X smooth size p h N
  let q := fun m : ℕ => (h (4*m) : ℝ) / (h (4*m+1) : ℝ)
  let a := fun j => (p (2*j)).1 - (p (2*j)).2
  obtain ⟨C,cp,bd⟩ := mass n d X smooth
  obtain ⟨m,hm,small⟩ := defect n d X smooth (8*C^2) (by positivity) (N+1)
  have qp : 0 < q m := by unfold q h; positivity
  obtain ⟨r,hr,good⟩ := BlockMass.average (fun j => (h j : ℝ) * (q m)^j)
    (fun j => (a j : ℝ) * (q m)^j) (fun _ => by positivity) (fun _ => by positivity)
    m C cp (bd m (by omega)) small
  exact ⟨r,by omega,BlockMass.tilt h a _ qp r good⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1
