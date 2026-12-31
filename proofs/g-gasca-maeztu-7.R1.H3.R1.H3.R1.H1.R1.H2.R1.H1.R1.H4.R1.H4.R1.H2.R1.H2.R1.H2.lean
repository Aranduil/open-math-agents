import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
/-!
# Four matchings on a stable three-point cut

Original degree-seven problem by @thatoneguy006, cut reduction by @drdedge.

Write Z = X + Y. Inside the cut a nonidentity matching is an oriented cycle and
there is only one such orientation. On the four remaining rows three different
matchings force affine coordinates. With independent translations of X and Y
removed, and separate orderings of the three lists, they are

    X = (-a, -b, a-b, 0),  Y = (a+b, a, b, 0),  Z = (b, a-b, a, 0).

Each matching crossing the cut must now give a permutation of the Z-labels on
these four rows. The nonidentity stable cycle shows that any output outside the
Y-list reflects to a missing Y-label via q ↦ t - 2q, where t is the sum on
the triple after subtracting the same Y translation. These constraints force
a unique output tuple for fixed a,b,t. The two crossing labels therefore
contradict separation of the incidence counts.
-/
open Finset Function

namespace TripleCut

set_option synthInstance.maxSize 4000 in
set_option maxHeartbeats 1200000 in
lemma four_orders : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3) ∨
    (i = 0 ∧ j = 1 ∧ k = 3 ∧ l = 2) ∨
    (i = 0 ∧ j = 2 ∧ k = 1 ∧ l = 3) ∨
    (i = 0 ∧ j = 2 ∧ k = 3 ∧ l = 1) ∨
    (i = 0 ∧ j = 3 ∧ k = 1 ∧ l = 2) ∨
    (i = 0 ∧ j = 3 ∧ k = 2 ∧ l = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 2 ∧ l = 3) ∨
    (i = 1 ∧ j = 0 ∧ k = 3 ∧ l = 2) ∨
    (i = 1 ∧ j = 2 ∧ k = 0 ∧ l = 3) ∨
    (i = 1 ∧ j = 2 ∧ k = 3 ∧ l = 0) ∨
    (i = 1 ∧ j = 3 ∧ k = 0 ∧ l = 2) ∨
    (i = 1 ∧ j = 3 ∧ k = 2 ∧ l = 0) ∨
    (i = 2 ∧ j = 0 ∧ k = 1 ∧ l = 3) ∨
    (i = 2 ∧ j = 0 ∧ k = 3 ∧ l = 1) ∨
    (i = 2 ∧ j = 1 ∧ k = 0 ∧ l = 3) ∨
    (i = 2 ∧ j = 1 ∧ k = 3 ∧ l = 0) ∨
    (i = 2 ∧ j = 3 ∧ k = 0 ∧ l = 1) ∨
    (i = 2 ∧ j = 3 ∧ k = 1 ∧ l = 0) ∨
    (i = 3 ∧ j = 0 ∧ k = 1 ∧ l = 2) ∨
    (i = 3 ∧ j = 0 ∧ k = 2 ∧ l = 1) ∨
    (i = 3 ∧ j = 1 ∧ k = 0 ∧ l = 2) ∨
    (i = 3 ∧ j = 1 ∧ k = 2 ∧ l = 0) ∨
    (i = 3 ∧ j = 2 ∧ k = 0 ∧ l = 1) ∨
    (i = 3 ∧ j = 2 ∧ k = 1 ∧ l = 0) := by decide

set_option synthInstance.maxSize 4000 in
lemma no_fixed_orders : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    i ≠ 0 → j ≠ 1 → k ≠ 2 → l ≠ 3 →
    (i = 1 ∧ j = 0 ∧ k = 3 ∧ l = 2) ∨
    (i = 1 ∧ j = 2 ∧ k = 3 ∧ l = 0) ∨
    (i = 1 ∧ j = 3 ∧ k = 0 ∧ l = 2) ∨
    (i = 2 ∧ j = 0 ∧ k = 3 ∧ l = 1) ∨
    (i = 2 ∧ j = 3 ∧ k = 0 ∧ l = 1) ∨
    (i = 2 ∧ j = 3 ∧ k = 1 ∧ l = 0) ∨
    (i = 3 ∧ j = 0 ∧ k = 1 ∧ l = 2) ∨
    (i = 3 ∧ j = 2 ∧ k = 0 ∧ l = 1) ∨
    (i = 3 ∧ j = 2 ∧ k = 1 ∧ l = 0) := by decide

lemma hit_three (X Y : Fin 4 → ℚ) (P S : Equiv.Perm (Fin 4))
    (xh : Injective X) (yh : Injective Y) (law : ∀ i, X i + Y (P i) = X (S i) + Y (S i))
    (i j k l : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (p : P i = j) (q : P l = l) :
    X i + Y j = X k + Y k := by
  have cover (x : Fin 4) : x = i ∨ x = j ∨ x = k ∨ x = l := by
    have all : ({i,j,k,l} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        have h := Finset.card_eq_four.mpr
          ⟨i,j,k,l,ij,ik,il,jk,jl,kl,rfl⟩
        exact h)
    have hx : x ∈ ({i,j,k,l} : Finset (Fin 4)) := by rw [all]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have f : ∃ w, (w = i ∨ w = j ∨ w = k) ∧ X i + Y j = X w + Y w := by
    have h := law i
    rw [p] at h
    rcases cover (S i) with g|g|g|g
    · exact ⟨S i,Or.inl g,h⟩
    · exact ⟨S i,Or.inr (Or.inl g),h⟩
    · exact ⟨S i,Or.inr (Or.inr g),h⟩
    · rw [g] at h
      have m := law l
      rw [q] at m
      exact ⟨S l,(show (S l = i ∨ S l = j ∨ S l = k) from by
        rcases cover (S l) with f|f|f|f
        · exact Or.inl f
        · exact Or.inr (Or.inl f)
        · exact Or.inr (Or.inr f)
        · exact (il (S.injective (g.trans f.symm))).elim),h.trans m⟩
  obtain ⟨w,hw,eq⟩ := f
  rcases hw with rfl|rfl|rfl
  · exact (ij (yh (add_left_cancel eq.symm))).elim
  · exact (ij (xh (add_right_cancel eq))).elim
  · exact eq

lemma impossible_swap (X Y : Fin 4 → ℚ) (P S : Equiv.Perm (Fin 4))
    (xh : Injective X) (yh : Injective Y) (law : ∀ i, X i + Y (P i) = X (S i) + Y (S i))
    (i j k l : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (p : P i = j) (q : P j = i) (r : P k = k) (s : P l = l) : False := by
  have h1 := hit_three X Y P S xh yh law i j k l ij ik il jk jl kl p s
  have h2 := hit_three X Y P S xh yh law j i k l ij.symm jk jl ik il kl q s
  have h3 := hit_three X Y P S xh yh law i j l k ij il ik jl jk kl.symm p r
  have z : X i + Y j = X i + Y i ∨ X i + Y j = X j + Y j := by
    have c (z : Fin 4) : z = i ∨ z = j ∨ z = k ∨ z = l := by
      have hm : z ∈ ({i,j,k,l} : Finset (Fin 4)) := by
        rw [Finset.eq_univ_of_card _ (Finset.card_eq_four.mpr
          ⟨i,j,k,l,ij,ik,il,jk,jl,kl,rfl⟩)]
        exact Finset.mem_univ _
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have image (w) : X w + Y (P w) = X i + Y j := by
      rcases c w with rfl|rfl|rfl|rfl
      · rw [p]
      · rw [q,h2,h1]
      · rw [r,h1]
      · rw [s,h3]
    exact Or.inl ((image (S.symm i)).symm.trans (by simpa using law (S.symm i)))
  rcases z with h|h
  · exact ij (yh (add_left_cancel h.symm))
  · exact ij (xh (add_right_cancel h))

/-!
## Four-point matchings

Normalize a first matching to the diagonal. A moved row with second label
P(i) can only use a sum label from outside {i,P(i)}, by both injections.
A transposition is impossible. With one fixed point the forced equations
are the three opposite corners from `hit_three`, including when sum labels
coincide. Otherwise inspect the permutations without fixed points.
The resulting 32 equation patterns have five orbits under row relabeling.
-/
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
lemma patterns (X Y : Fin 4 → ℚ) (P S : Equiv.Perm (Fin 4))
    (xh : Injective X) (yh : Injective Y) (law : ∀ i, X i + Y (P i) = X (S i) + Y (S i))
    (mv : ∃ i, P i ≠ i) :
    (P 0 = 0 ∧ P 1 = 2 ∧ P 2 = 3 ∧ P 3 = 1 ∧
      X 1 + Y 2 = X 3 + Y 3 ∧
      X 2 + Y 3 = X 1 + Y 1 ∧
      X 3 + Y 1 = X 2 + Y 2) ∨
    (P 0 = 0 ∧ P 1 = 3 ∧ P 2 = 1 ∧ P 3 = 2 ∧
      X 1 + Y 3 = X 2 + Y 2 ∧
      X 2 + Y 1 = X 3 + Y 3 ∧
      X 3 + Y 2 = X 1 + Y 1) ∨
    (P 0 = 1 ∧ P 1 = 0 ∧ P 2 = 3 ∧ P 3 = 2 ∧
      X 0 + Y 1 = X 2 + Y 2 ∧
      X 1 + Y 0 = X 3 + Y 3 ∧
      X 2 + Y 3 = X 0 + Y 0 ∧
      X 3 + Y 2 = X 1 + Y 1) ∨
    (P 0 = 1 ∧ P 1 = 0 ∧ P 2 = 3 ∧ P 3 = 2 ∧
      X 0 + Y 1 = X 2 + Y 2 ∧
      X 1 + Y 0 = X 3 + Y 3 ∧
      X 2 + Y 3 = X 1 + Y 1 ∧
      X 3 + Y 2 = X 0 + Y 0) ∨
    (P 0 = 1 ∧ P 1 = 0 ∧ P 2 = 3 ∧ P 3 = 2 ∧
      X 0 + Y 1 = X 3 + Y 3 ∧
      X 1 + Y 0 = X 2 + Y 2 ∧
      X 2 + Y 3 = X 0 + Y 0 ∧
      X 3 + Y 2 = X 1 + Y 1) ∨
    (P 0 = 1 ∧ P 1 = 0 ∧ P 2 = 3 ∧ P 3 = 2 ∧
      X 0 + Y 1 = X 3 + Y 3 ∧
      X 1 + Y 0 = X 2 + Y 2 ∧
      X 2 + Y 3 = X 1 + Y 1 ∧
      X 3 + Y 2 = X 0 + Y 0) ∨
    (P 0 = 1 ∧ P 1 = 2 ∧ P 2 = 0 ∧ P 3 = 3 ∧
      X 0 + Y 1 = X 2 + Y 2 ∧
      X 1 + Y 2 = X 0 + Y 0 ∧
      X 2 + Y 0 = X 1 + Y 1) ∨
    (P 0 = 1 ∧ P 1 = 2 ∧ P 2 = 3 ∧ P 3 = 0 ∧
      X 0 + Y 1 = X 2 + Y 2 ∧
      X 1 + Y 2 = X 3 + Y 3 ∧
      X 2 + Y 3 = X 0 + Y 0 ∧
      X 3 + Y 0 = X 1 + Y 1) ∨
    (P 0 = 1 ∧ P 1 = 2 ∧ P 2 = 3 ∧ P 3 = 0 ∧
      X 0 + Y 1 = X 3 + Y 3 ∧
      X 1 + Y 2 = X 0 + Y 0 ∧
      X 2 + Y 3 = X 1 + Y 1 ∧
      X 3 + Y 0 = X 2 + Y 2) ∨
    (P 0 = 1 ∧ P 1 = 3 ∧ P 2 = 0 ∧ P 3 = 2 ∧
      X 0 + Y 1 = X 2 + Y 2 ∧
      X 1 + Y 3 = X 0 + Y 0 ∧
      X 2 + Y 0 = X 3 + Y 3 ∧
      X 3 + Y 2 = X 1 + Y 1) ∨
    (P 0 = 1 ∧ P 1 = 3 ∧ P 2 = 0 ∧ P 3 = 2 ∧
      X 0 + Y 1 = X 3 + Y 3 ∧
      X 1 + Y 3 = X 2 + Y 2 ∧
      X 2 + Y 0 = X 1 + Y 1 ∧
      X 3 + Y 2 = X 0 + Y 0) ∨
    (P 0 = 1 ∧ P 1 = 3 ∧ P 2 = 2 ∧ P 3 = 0 ∧
      X 0 + Y 1 = X 3 + Y 3 ∧
      X 1 + Y 3 = X 0 + Y 0 ∧
      X 3 + Y 0 = X 1 + Y 1) ∨
    (P 0 = 2 ∧ P 1 = 0 ∧ P 2 = 1 ∧ P 3 = 3 ∧
      X 0 + Y 2 = X 1 + Y 1 ∧
      X 1 + Y 0 = X 2 + Y 2 ∧
      X 2 + Y 1 = X 0 + Y 0) ∨
    (P 0 = 2 ∧ P 1 = 0 ∧ P 2 = 3 ∧ P 3 = 1 ∧
      X 0 + Y 2 = X 1 + Y 1 ∧
      X 1 + Y 0 = X 3 + Y 3 ∧
      X 2 + Y 3 = X 0 + Y 0 ∧
      X 3 + Y 1 = X 2 + Y 2) ∨
    (P 0 = 2 ∧ P 1 = 0 ∧ P 2 = 3 ∧ P 3 = 1 ∧
      X 0 + Y 2 = X 3 + Y 3 ∧
      X 1 + Y 0 = X 2 + Y 2 ∧
      X 2 + Y 3 = X 1 + Y 1 ∧
      X 3 + Y 1 = X 0 + Y 0) ∨
    (P 0 = 2 ∧ P 1 = 1 ∧ P 2 = 3 ∧ P 3 = 0 ∧
      X 0 + Y 2 = X 3 + Y 3 ∧
      X 2 + Y 3 = X 0 + Y 0 ∧
      X 3 + Y 0 = X 2 + Y 2) ∨
    (P 0 = 2 ∧ P 1 = 3 ∧ P 2 = 0 ∧ P 3 = 1 ∧
      X 0 + Y 2 = X 1 + Y 1 ∧
      X 1 + Y 3 = X 0 + Y 0 ∧
      X 2 + Y 0 = X 3 + Y 3 ∧
      X 3 + Y 1 = X 2 + Y 2) ∨
    (P 0 = 2 ∧ P 1 = 3 ∧ P 2 = 0 ∧ P 3 = 1 ∧
      X 0 + Y 2 = X 1 + Y 1 ∧
      X 1 + Y 3 = X 2 + Y 2 ∧
      X 2 + Y 0 = X 3 + Y 3 ∧
      X 3 + Y 1 = X 0 + Y 0) ∨
    (P 0 = 2 ∧ P 1 = 3 ∧ P 2 = 0 ∧ P 3 = 1 ∧
      X 0 + Y 2 = X 3 + Y 3 ∧
      X 1 + Y 3 = X 0 + Y 0 ∧
      X 2 + Y 0 = X 1 + Y 1 ∧
      X 3 + Y 1 = X 2 + Y 2) ∨
    (P 0 = 2 ∧ P 1 = 3 ∧ P 2 = 0 ∧ P 3 = 1 ∧
      X 0 + Y 2 = X 3 + Y 3 ∧
      X 1 + Y 3 = X 2 + Y 2 ∧
      X 2 + Y 0 = X 1 + Y 1 ∧
      X 3 + Y 1 = X 0 + Y 0) ∨
    (P 0 = 2 ∧ P 1 = 3 ∧ P 2 = 1 ∧ P 3 = 0 ∧
      X 0 + Y 2 = X 1 + Y 1 ∧
      X 1 + Y 3 = X 0 + Y 0 ∧
      X 2 + Y 1 = X 3 + Y 3 ∧
      X 3 + Y 0 = X 2 + Y 2) ∨
    (P 0 = 2 ∧ P 1 = 3 ∧ P 2 = 1 ∧ P 3 = 0 ∧
      X 0 + Y 2 = X 3 + Y 3 ∧
      X 1 + Y 3 = X 2 + Y 2 ∧
      X 2 + Y 1 = X 0 + Y 0 ∧
      X 3 + Y 0 = X 1 + Y 1) ∨
    (P 0 = 3 ∧ P 1 = 0 ∧ P 2 = 1 ∧ P 3 = 2 ∧
      X 0 + Y 3 = X 1 + Y 1 ∧
      X 1 + Y 0 = X 2 + Y 2 ∧
      X 2 + Y 1 = X 3 + Y 3 ∧
      X 3 + Y 2 = X 0 + Y 0) ∨
    (P 0 = 3 ∧ P 1 = 0 ∧ P 2 = 1 ∧ P 3 = 2 ∧
      X 0 + Y 3 = X 2 + Y 2 ∧
      X 1 + Y 0 = X 3 + Y 3 ∧
      X 2 + Y 1 = X 0 + Y 0 ∧
      X 3 + Y 2 = X 1 + Y 1) ∨
    (P 0 = 3 ∧ P 1 = 0 ∧ P 2 = 2 ∧ P 3 = 1 ∧
      X 0 + Y 3 = X 1 + Y 1 ∧
      X 1 + Y 0 = X 3 + Y 3 ∧
      X 3 + Y 1 = X 0 + Y 0) ∨
    (P 0 = 3 ∧ P 1 = 1 ∧ P 2 = 0 ∧ P 3 = 2 ∧
      X 0 + Y 3 = X 2 + Y 2 ∧
      X 2 + Y 0 = X 3 + Y 3 ∧
      X 3 + Y 2 = X 0 + Y 0) ∨
    (P 0 = 3 ∧ P 1 = 2 ∧ P 2 = 0 ∧ P 3 = 1 ∧
      X 0 + Y 3 = X 1 + Y 1 ∧
      X 1 + Y 2 = X 0 + Y 0 ∧
      X 2 + Y 0 = X 3 + Y 3 ∧
      X 3 + Y 1 = X 2 + Y 2) ∨
    (P 0 = 3 ∧ P 1 = 2 ∧ P 2 = 0 ∧ P 3 = 1 ∧
      X 0 + Y 3 = X 2 + Y 2 ∧
      X 1 + Y 2 = X 3 + Y 3 ∧
      X 2 + Y 0 = X 1 + Y 1 ∧
      X 3 + Y 1 = X 0 + Y 0) ∨
    (P 0 = 3 ∧ P 1 = 2 ∧ P 2 = 1 ∧ P 3 = 0 ∧
      X 0 + Y 3 = X 1 + Y 1 ∧
      X 1 + Y 2 = X 0 + Y 0 ∧
      X 2 + Y 1 = X 3 + Y 3 ∧
      X 3 + Y 0 = X 2 + Y 2) ∨
    (P 0 = 3 ∧ P 1 = 2 ∧ P 2 = 1 ∧ P 3 = 0 ∧
      X 0 + Y 3 = X 1 + Y 1 ∧
      X 1 + Y 2 = X 3 + Y 3 ∧
      X 2 + Y 1 = X 0 + Y 0 ∧
      X 3 + Y 0 = X 2 + Y 2) ∨
    (P 0 = 3 ∧ P 1 = 2 ∧ P 2 = 1 ∧ P 3 = 0 ∧
      X 0 + Y 3 = X 2 + Y 2 ∧
      X 1 + Y 2 = X 0 + Y 0 ∧
      X 2 + Y 1 = X 3 + Y 3 ∧
      X 3 + Y 0 = X 1 + Y 1) ∨
    (P 0 = 3 ∧ P 1 = 2 ∧ P 2 = 1 ∧ P 3 = 0 ∧
      X 0 + Y 3 = X 2 + Y 2 ∧
      X 1 + Y 2 = X 3 + Y 3 ∧
      X 2 + Y 1 = X 0 + Y 0 ∧
      X 3 + Y 0 = X 1 + Y 1) := by
  have pi := P.injective
  have si := S.injective
  have reach (i) (h : P i ≠ i) : S i ≠ i ∧ S i ≠ P i := by
    constructor
    · intro e
      have le := law i
      rw [e] at le
      exact h (yh (add_left_cancel le))
    · intro e
      have le := law i
      rw [e] at le
      exact h (xh (add_right_cancel le.symm))
  have orders := four_orders (P 0) (P 1) (P 2) (P 3)
    (pi.ne (by decide)) (pi.ne (by decide)) (pi.ne (by decide))
    (pi.ne (by decide)) (pi.ne (by decide)) (pi.ne (by decide))
  rcases orders with
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩|
    ⟨p0,p1,p2,p3⟩
  · obtain ⟨i,hi⟩ := mv
    fin_cases i <;> first | exact (hi p0).elim | exact (hi p1).elim | exact (hi p2).elim | exact (hi p3).elim
  · exact (impossible_swap X Y P S xh yh law 2 3 0 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p2 p3 p0 p1).elim
  · exact (impossible_swap X Y P S xh yh law 1 2 0 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p1 p2 p0 p3).elim
  · exact Or.inl ⟨p0,p1,p2,p3,
      hit_three X Y P S xh yh law 1 2 3 0
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p1 p0,
      hit_three X Y P S xh yh law 2 3 1 0
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p2 p0,
      hit_three X Y P S xh yh law 3 1 2 0
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p3 p0⟩
  · exact Or.inr (Or.inl ⟨p0,p1,p2,p3,
      hit_three X Y P S xh yh law 1 3 2 0
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p1 p0,
      hit_three X Y P S xh yh law 2 1 3 0
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p2 p0,
      hit_three X Y P S xh yh law 3 2 1 0
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p3 p0⟩)
  · exact (impossible_swap X Y P S xh yh law 1 3 0 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p1 p3 p0 p2).elim
  · exact (impossible_swap X Y P S xh yh law 0 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p0 p1 p2 p3).elim
  · have x0 := reach 0 (p0.trans_ne (by decide))
    have x1 := reach 1 (p1.trans_ne (by decide))
    have x2 := reach 2 (p2.trans_ne (by decide))
    have x3 := reach 3 (p3.trans_ne (by decide))
    have se := no_fixed_orders (S 0) (S 1) (S 2) (S 3)
      (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) x0.1 x1.1 x2.1 x3.1
    rcases se with
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
      hit_three X Y P S xh yh law 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p0 p3,
      hit_three X Y P S xh yh law 1 2 0 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p1 p3,
      hit_three X Y P S xh yh law 2 0 1 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p2 p3⟩))))))
  · have x0 := reach 0 (p0.trans_ne (by decide))
    have x1 := reach 1 (p1.trans_ne (by decide))
    have x2 := reach 2 (p2.trans_ne (by decide))
    have x3 := reach 3 (p3.trans_ne (by decide))
    have se := no_fixed_orders (S 0) (S 1) (S 2) (S 3)
      (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) x0.1 x1.1 x2.1 x3.1
    rcases se with
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x2.2 (s2.trans p2.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))))))
    · exact (x3.2 (s3.trans p3.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))))))))
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact (x1.2 (s1.trans p1.symm)).elim
  · have x0 := reach 0 (p0.trans_ne (by decide))
    have x1 := reach 1 (p1.trans_ne (by decide))
    have x2 := reach 2 (p2.trans_ne (by decide))
    have x3 := reach 3 (p3.trans_ne (by decide))
    have se := no_fixed_orders (S 0) (S 1) (S 2) (S 3)
      (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) x0.1 x1.1 x2.1 x3.1
    rcases se with
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))))))))
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact (x3.2 (s3.trans p3.symm)).elim
    · exact (x2.2 (s2.trans p2.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
      hit_three X Y P S xh yh law 0 1 3 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p0 p2,
      hit_three X Y P S xh yh law 1 3 0 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p1 p2,
      hit_three X Y P S xh yh law 3 0 1 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p3 p2⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
      hit_three X Y P S xh yh law 0 2 1 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p0 p3,
      hit_three X Y P S xh yh law 1 0 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p1 p3,
      hit_three X Y P S xh yh law 2 1 0 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p2 p3⟩))))))))))))
  · have x0 := reach 0 (p0.trans_ne (by decide))
    have x1 := reach 1 (p1.trans_ne (by decide))
    have x2 := reach 2 (p2.trans_ne (by decide))
    have x3 := reach 3 (p3.trans_ne (by decide))
    have se := no_fixed_orders (S 0) (S 1) (S 2) (S 3)
      (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) x0.1 x1.1 x2.1 x3.1
    rcases se with
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact (x2.2 (s2.trans p2.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))))))))))))
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact (x3.2 (s3.trans p3.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))))))))))))))
  · exact (impossible_swap X Y P S xh yh law 0 2 1 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p0 p2 p1 p3).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
      hit_three X Y P S xh yh law 0 2 3 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p0 p1,
      hit_three X Y P S xh yh law 2 3 0 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p2 p1,
      hit_three X Y P S xh yh law 3 0 2 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p3 p1⟩)))))))))))))))
  · have x0 := reach 0 (p0.trans_ne (by decide))
    have x1 := reach 1 (p1.trans_ne (by decide))
    have x2 := reach 2 (p2.trans_ne (by decide))
    have x3 := reach 3 (p3.trans_ne (by decide))
    have se := no_fixed_orders (S 0) (S 1) (S 2) (S 3)
      (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) x0.1 x1.1 x2.1 x3.1
    rcases se with
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))))))))))))))))
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))))))))))))))))))
    · exact (x2.2 (s2.trans p2.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))))))))))))))))))
  · have x0 := reach 0 (p0.trans_ne (by decide))
    have x1 := reach 1 (p1.trans_ne (by decide))
    have x2 := reach 2 (p2.trans_ne (by decide))
    have x3 := reach 3 (p3.trans_ne (by decide))
    have se := no_fixed_orders (S 0) (S 1) (S 2) (S 3)
      (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) x0.1 x1.1 x2.1 x3.1
    rcases se with
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))))))))))))))))))))
    · exact (x3.2 (s3.trans p3.symm)).elim
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x2.2 (s2.trans p2.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))))))))))))))))))))
    · exact (x2.2 (s2.trans p2.symm)).elim
  · have x0 := reach 0 (p0.trans_ne (by decide))
    have x1 := reach 1 (p1.trans_ne (by decide))
    have x2 := reach 2 (p2.trans_ne (by decide))
    have x3 := reach 3 (p3.trans_ne (by decide))
    have se := no_fixed_orders (S 0) (S 1) (S 2) (S 3)
      (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) x0.1 x1.1 x2.1 x3.1
    rcases se with
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))))))))))))))))))))))
    · exact (x3.2 (s3.trans p3.symm)).elim
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))))))))))))))))))))))
    · exact (x2.2 (s2.trans p2.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
      hit_three X Y P S xh yh law 0 3 1 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p0 p2,
      hit_three X Y P S xh yh law 1 0 3 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p1 p2,
      hit_three X Y P S xh yh law 3 1 0 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p3 p2⟩))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
      hit_three X Y P S xh yh law 0 3 2 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p0 p1,
      hit_three X Y P S xh yh law 2 0 3 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p2 p1,
      hit_three X Y P S xh yh law 3 2 0 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p3 p1⟩)))))))))))))))))))))))))
  · exact (impossible_swap X Y P S xh yh law 0 3 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p0 p3 p1 p2).elim
  · have x0 := reach 0 (p0.trans_ne (by decide))
    have x1 := reach 1 (p1.trans_ne (by decide))
    have x2 := reach 2 (p2.trans_ne (by decide))
    have x3 := reach 3 (p3.trans_ne (by decide))
    have se := no_fixed_orders (S 0) (S 1) (S 2) (S 3)
      (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) x0.1 x1.1 x2.1 x3.1
    rcases se with
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))))))))))))))))))))))))))
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact (x2.2 (s2.trans p2.symm)).elim
    · exact (x3.2 (s3.trans p3.symm)).elim
    · exact (x2.2 (s2.trans p2.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))))))))))))))))))))))))))
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
  · have x0 := reach 0 (p0.trans_ne (by decide))
    have x1 := reach 1 (p1.trans_ne (by decide))
    have x2 := reach 2 (p2.trans_ne (by decide))
    have x3 := reach 3 (p3.trans_ne (by decide))
    have se := no_fixed_orders (S 0) (S 1) (S 2) (S 3)
      (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) (si.ne (by decide)) x0.1 x1.1 x2.1 x3.1
    rcases se with
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩|
      ⟨s0,s1,s2,s3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))))))))))))))))))))))))))))
    · exact (x1.2 (s1.trans p1.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨p0,p1,p2,p3,
        by simpa only [p0,s0] using law 0,
        by simpa only [p1,s1] using law 1,
        by simpa only [p2,s2] using law 2,
        by simpa only [p3,s3] using law 3⟩)))))))))))))))))))))))))))))))
    · exact (x2.2 (s2.trans p2.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
    · exact (x0.2 (s0.trans p0.symm)).elim
set_option maxHeartbeats 900000 in
lemma normalize (X Y : Fin 4 → ℚ) (P S : Equiv.Perm (Fin 4))
    (xh : Injective X) (yh : Injective Y) (law : ∀ i, X i + Y (P i) = X (S i) + Y (S i))
    (mv : ∃ i, P i ≠ i) :
    ∃ e : Equiv.Perm (Fin 4),
    (P (e 0) = (e 0) ∧ P (e 1) = (e 2) ∧ P (e 2) = (e 3) ∧ P (e 3) = (e 1) ∧
      X (e 1) + Y (e 2) = X (e 3) + Y (e 3) ∧
      X (e 2) + Y (e 3) = X (e 1) + Y (e 1) ∧
      X (e 3) + Y (e 1) = X (e 2) + Y (e 2)) ∨
    (P (e 0) = (e 1) ∧ P (e 1) = (e 0) ∧ P (e 2) = (e 3) ∧ P (e 3) = (e 2) ∧
      X (e 0) + Y (e 1) = X (e 2) + Y (e 2) ∧
      X (e 1) + Y (e 0) = X (e 3) + Y (e 3) ∧
      X (e 2) + Y (e 3) = X (e 0) + Y (e 0) ∧
      X (e 3) + Y (e 2) = X (e 1) + Y (e 1)) ∨
    (P (e 0) = (e 1) ∧ P (e 1) = (e 0) ∧ P (e 2) = (e 3) ∧ P (e 3) = (e 2) ∧
      X (e 0) + Y (e 1) = X (e 2) + Y (e 2) ∧
      X (e 1) + Y (e 0) = X (e 3) + Y (e 3) ∧
      X (e 2) + Y (e 3) = X (e 1) + Y (e 1) ∧
      X (e 3) + Y (e 2) = X (e 0) + Y (e 0)) ∨
    (P (e 0) = (e 1) ∧ P (e 1) = (e 2) ∧ P (e 2) = (e 3) ∧ P (e 3) = (e 0) ∧
      X (e 0) + Y (e 1) = X (e 2) + Y (e 2) ∧
      X (e 1) + Y (e 2) = X (e 3) + Y (e 3) ∧
      X (e 2) + Y (e 3) = X (e 0) + Y (e 0) ∧
      X (e 3) + Y (e 0) = X (e 1) + Y (e 1)) ∨
    (P (e 0) = (e 1) ∧ P (e 1) = (e 2) ∧ P (e 2) = (e 3) ∧ P (e 3) = (e 0) ∧
      X (e 0) + Y (e 1) = X (e 3) + Y (e 3) ∧
      X (e 1) + Y (e 2) = X (e 0) + Y (e 0) ∧
      X (e 2) + Y (e 3) = X (e 1) + Y (e 1) ∧
      X (e 3) + Y (e 0) = X (e 2) + Y (e 2)) := by
  rcases patterns X Y P S xh yh law mv with
      ⟨p0,p1,p2,p3,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e3⟩|
      ⟨p0,p1,p2,p3,e0,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩|
      ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩
  · exact ⟨(Equiv.refl (Fin 4)),
      Or.inl ⟨p0,p1,p2,p3,e1,e2,e3⟩⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3),
      Or.inl ⟨p0,p1,p3,p2,e1,e3,e2⟩⟩
  · exact ⟨(Equiv.refl (Fin 4)),
      Or.inr (Or.inl ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩)⟩
  · exact ⟨(Equiv.refl (Fin 4)),
      Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩))⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3),
      Or.inr (Or.inr (Or.inl ⟨p0,p1,p3,p2,e0,e1,e3,e2⟩))⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3),
      Or.inr (Or.inl ⟨p0,p1,p3,p2,e0,e1,e3,e2⟩)⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3).trans ((Equiv.swap (0:Fin 4) 3))),
      Or.inl ⟨p3,p0,p1,p2,e0,e1,e2⟩⟩
  · exact ⟨(Equiv.refl (Fin 4)),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩)))⟩
  · exact ⟨(Equiv.refl (Fin 4)),
      Or.inr (Or.inr (Or.inr (Or.inr (⟨p0,p1,p2,p3,e0,e1,e2,e3⟩))))⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3),
      Or.inr (Or.inr (Or.inr (Or.inr (⟨p0,p1,p3,p2,e0,e1,e3,e2⟩))))⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p1,p3,p2,e0,e1,e3,e2⟩)))⟩
  · exact ⟨(Equiv.swap (1:Fin 4) 2).trans ((Equiv.swap (0:Fin 4) 2)),
      Or.inl ⟨p2,p0,p1,p3,e0,e1,e3⟩⟩
  · exact ⟨(Equiv.swap (1:Fin 4) 3).trans ((Equiv.swap (0:Fin 4) 3)),
      Or.inl ⟨p3,p0,p2,p1,e0,e2,e1⟩⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2)),
      Or.inr (Or.inr (Or.inr (Or.inr (⟨p0,p2,p3,p1,e0,e2,e3,e1⟩))))⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2)),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p2,p3,p1,e0,e2,e3,e1⟩)))⟩
  · exact ⟨(Equiv.swap (0:Fin 4) 1),
      Or.inl ⟨p1,p0,p2,p3,e0,e2,e3⟩⟩
  · exact ⟨(Equiv.swap (1:Fin 4) 2),
      Or.inr (Or.inl ⟨p0,p2,p1,p3,e0,e2,e1,e3⟩)⟩
  · exact ⟨(Equiv.swap (1:Fin 4) 2),
      Or.inr (Or.inr (Or.inl ⟨p0,p2,p1,p3,e0,e2,e1,e3⟩))⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2)),
      Or.inr (Or.inr (Or.inl ⟨p0,p2,p3,p1,e0,e2,e3,e1⟩))⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2)),
      Or.inr (Or.inl ⟨p0,p2,p3,p1,e0,e2,e3,e1⟩)⟩
  · exact ⟨(Equiv.swap (1:Fin 4) 2),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p2,p1,p3,e0,e2,e1,e3⟩)))⟩
  · exact ⟨(Equiv.swap (1:Fin 4) 2),
      Or.inr (Or.inr (Or.inr (Or.inr (⟨p0,p2,p1,p3,e0,e2,e1,e3⟩))))⟩
  · exact ⟨(Equiv.swap (1:Fin 4) 3),
      Or.inr (Or.inr (Or.inr (Or.inr (⟨p0,p3,p2,p1,e0,e3,e2,e1⟩))))⟩
  · exact ⟨(Equiv.swap (1:Fin 4) 3),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p3,p2,p1,e0,e3,e2,e1⟩)))⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2).trans ((Equiv.swap (0:Fin 4) 2))),
      Or.inl ⟨p2,p0,p3,p1,e0,e3,e1⟩⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (0:Fin 4) 1)),
      Or.inl ⟨p1,p0,p3,p2,e0,e3,e2⟩⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3)),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨p0,p3,p1,p2,e0,e3,e1,e2⟩)))⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3)),
      Or.inr (Or.inr (Or.inr (Or.inr (⟨p0,p3,p1,p2,e0,e3,e1,e2⟩))))⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3)),
      Or.inr (Or.inl ⟨p0,p3,p1,p2,e0,e3,e1,e2⟩)⟩
  · exact ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3)),
      Or.inr (Or.inr (Or.inl ⟨p0,p3,p1,p2,e0,e3,e1,e2⟩))⟩
  · exact ⟨(Equiv.swap (1:Fin 4) 3),
      Or.inr (Or.inr (Or.inl ⟨p0,p3,p2,p1,e0,e3,e2,e1⟩))⟩
  · exact ⟨(Equiv.swap (1:Fin 4) 3),
      Or.inr (Or.inl ⟨p0,p3,p2,p1,e0,e3,e2,e1⟩)⟩

/-!
The five fits compare the representative against each possible third matching.
The e-equations come from the representative and the w-equations come from the
third matching. Each branch exhibits either a forced collision, repeated
matching or explicit coordinates for X, Y and X+Y. The three lists may use
different orders. All arithmetic eliminations use exact rational equalities.
-/
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
lemma fit0 (X Y : Fin 4 → ℚ) (P Q T : Equiv.Perm (Fin 4))
    (xh : Injective X) (yh : Injective Y)
    (law : ∀ i, X i + Y (Q i) = X (T i) + Y (T i))
    (mv : ∃ i, Q i ≠ i) (sep : P ≠ Q)
    (h : (P 0 = 0 ∧ P 1 = 2 ∧ P 2 = 3 ∧ P 3 = 1 ∧
      X 1 + Y 2 = X 3 + Y 3 ∧
      X 2 + Y 3 = X 1 + Y 1 ∧
      X 3 + Y 1 = X 2 + Y 2)) :
    ∃ (e g d : Equiv.Perm (Fin 4)) (a b r v : ℚ),
      (∀ i, X (e i) = r + ![-a,-b,a-b,0] i) ∧
      (∀ i, Y (g i) = v + ![a+b,a,b,0] i) ∧
      (∀ i, X (d i) + Y (d i) = r + v + ![b,a-b,a,0] i) := by
  obtain ⟨p0,p1,p2,p3,e1,e2,e3⟩ := h
  rcases patterns X Y Q T xh yh law mv with
      ⟨q0,q1,q2,q3,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w3⟩|
      ⟨q0,q1,q2,q3,w0,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e1,e2,e3,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · refine ⟨(Equiv.refl (Fin 4)),
        (Equiv.refl (Fin 4)),
        (Equiv.refl (Fin 4)),
        (X 3 - X 0),(X 3 - X 1),X 3,Y 3,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 3 + (-(X 3 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 = X 3 + (-(X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 = X 3 + ((X 3 - X 0) - (X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 = X 3 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change Y 0 = Y 3 + ((X 3 - X 0) + (X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 1 = Y 3 + ((X 3 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 2 = Y 3 + ((X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 3 = Y 3 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 3 + Y 3 + ((X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 + Y 1 = X 3 + Y 3 + ((X 3 - X 0) - (X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 + Y 2 = X 3 + Y 3 + ((X 3 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 + Y 3 = X 3 + Y 3 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
  · refine ⟨(Equiv.refl (Fin 4)),
        (Equiv.refl (Fin 4)),
        (Equiv.refl (Fin 4)),
        (X 3 - X 0),(X 3 - X 1),X 3,Y 3,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 3 + (-(X 3 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 = X 3 + (-(X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 = X 3 + ((X 3 - X 0) - (X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 = X 3 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change Y 0 = Y 3 + ((X 3 - X 0) + (X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 1 = Y 3 + ((X 3 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 2 = Y 3 + ((X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 3 = Y 3 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 3 + Y 3 + ((X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 + Y 1 = X 3 + Y 3 + ((X 3 - X 0) - (X 3 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 + Y 2 = X 3 + Y 3 + ((X 3 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 + Y 3 = X 3 + Y 3 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e1,e2,e3,w0,w1,w2])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (yh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (yh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · refine ⟨(Equiv.swap (1:Fin 4) 3),
        (Equiv.swap (2:Fin 4) 3),
        (Equiv.swap (1:Fin 4) 2),
        (X 1 - X 0),(X 1 - X 3),X 1,Y 2,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 1 + (-(X 1 - X 0))
        linarith only [e1,e2,e3,w0,w1,w3]
      · change X 3 = X 1 + (-(X 1 - X 3))
        linarith only [e1,e2,e3,w0,w1,w3]
      · change X 2 = X 1 + ((X 1 - X 0) - (X 1 - X 3))
        linarith only [e1,e2,e3,w0,w1,w3]
      · change X 1 = X 1 + (0)
        linarith only [e1,e2,e3,w0,w1,w3]
    · intro i; fin_cases i
      · change Y 0 = Y 2 + ((X 1 - X 0) + (X 1 - X 3))
        linarith only [e1,e2,e3,w0,w1,w3]
      · change Y 1 = Y 2 + ((X 1 - X 0))
        linarith only [e1,e2,e3,w0,w1,w3]
      · change Y 3 = Y 2 + ((X 1 - X 3))
        linarith only [e1,e2,e3,w0,w1,w3]
      · change Y 2 = Y 2 + (0)
        linarith only [e1,e2,e3,w0,w1,w3]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 1 + Y 2 + ((X 1 - X 3))
        linarith only [e1,e2,e3,w0,w1,w3]
      · change X 2 + Y 2 = X 1 + Y 2 + ((X 1 - X 0) - (X 1 - X 3))
        linarith only [e1,e2,e3,w0,w1,w3]
      · change X 1 + Y 1 = X 1 + Y 2 + ((X 1 - X 0))
        linarith only [e1,e2,e3,w0,w1,w3]
      · change X 3 + Y 3 = X 1 + Y 2 + (0)
        linarith only [e1,e2,e3,w0,w1,w3]
  · refine ⟨(Equiv.swap (2:Fin 4) 3),
        (Equiv.swap (1:Fin 4) 2),
        (Equiv.swap (1:Fin 4) 3),
        (X 2 - X 0),(X 2 - X 1),X 2,Y 3,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 2 + (-(X 2 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2]
      · change X 1 = X 2 + (-(X 2 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2]
      · change X 3 = X 2 + ((X 2 - X 0) - (X 2 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2]
      · change X 2 = X 2 + (0)
        linarith only [e1,e2,e3,w0,w1,w2]
    · intro i; fin_cases i
      · change Y 0 = Y 3 + ((X 2 - X 0) + (X 2 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2]
      · change Y 2 = Y 3 + ((X 2 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2]
      · change Y 1 = Y 3 + ((X 2 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2]
      · change Y 3 = Y 3 + (0)
        linarith only [e1,e2,e3,w0,w1,w2]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 2 + Y 3 + ((X 2 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2]
      · change X 3 + Y 3 = X 2 + Y 3 + ((X 2 - X 0) - (X 2 - X 1))
        linarith only [e1,e2,e3,w0,w1,w2]
      · change X 2 + Y 2 = X 2 + Y 3 + ((X 2 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2]
      · change X 1 + Y 1 = X 2 + Y 3 + (0)
        linarith only [e1,e2,e3,w0,w1,w2]
  · exact (yh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e1,e2,e3,w0,w2,w3])).elim
  · refine ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2)),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2)),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2)),
        (X 1 - X 0),(X 1 - X 2),X 1,Y 1,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 1 + (-(X 1 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 = X 1 + (-(X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 = X 1 + ((X 1 - X 0) - (X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 = X 1 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change Y 0 = Y 1 + ((X 1 - X 0) + (X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 2 = Y 1 + ((X 1 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 3 = Y 1 + ((X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 1 = Y 1 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 1 + Y 1 + ((X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 + Y 2 = X 1 + Y 1 + ((X 1 - X 0) - (X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 + Y 3 = X 1 + Y 1 + ((X 1 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 + Y 1 = X 1 + Y 1 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
  · refine ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2)),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2)),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2)),
        (X 1 - X 0),(X 1 - X 2),X 1,Y 1,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 1 + (-(X 1 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 = X 1 + (-(X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 = X 1 + ((X 1 - X 0) - (X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 = X 1 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change Y 0 = Y 1 + ((X 1 - X 0) + (X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 2 = Y 1 + ((X 1 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 3 = Y 1 + ((X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 1 = Y 1 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 1 + Y 1 + ((X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 + Y 2 = X 1 + Y 1 + ((X 1 - X 0) - (X 1 - X 2))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 + Y 3 = X 1 + Y 1 + ((X 1 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 + Y 1 = X 1 + Y 1 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (yh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (yh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e1,e2,e3,w0,w1,w3])).elim
  · refine ⟨(Equiv.swap (1:Fin 4) 2),
        (Equiv.swap (1:Fin 4) 3),
        (Equiv.swap (2:Fin 4) 3),
        (X 3 - X 0),(X 3 - X 2),X 3,Y 1,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 3 + (-(X 3 - X 0))
        linarith only [e1,e2,e3,w0,w2,w3]
      · change X 2 = X 3 + (-(X 3 - X 2))
        linarith only [e1,e2,e3,w0,w2,w3]
      · change X 1 = X 3 + ((X 3 - X 0) - (X 3 - X 2))
        linarith only [e1,e2,e3,w0,w2,w3]
      · change X 3 = X 3 + (0)
        linarith only [e1,e2,e3,w0,w2,w3]
    · intro i; fin_cases i
      · change Y 0 = Y 1 + ((X 3 - X 0) + (X 3 - X 2))
        linarith only [e1,e2,e3,w0,w2,w3]
      · change Y 3 = Y 1 + ((X 3 - X 0))
        linarith only [e1,e2,e3,w0,w2,w3]
      · change Y 2 = Y 1 + ((X 3 - X 2))
        linarith only [e1,e2,e3,w0,w2,w3]
      · change Y 1 = Y 1 + (0)
        linarith only [e1,e2,e3,w0,w2,w3]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 3 + Y 1 + ((X 3 - X 2))
        linarith only [e1,e2,e3,w0,w2,w3]
      · change X 1 + Y 1 = X 3 + Y 1 + ((X 3 - X 0) - (X 3 - X 2))
        linarith only [e1,e2,e3,w0,w2,w3]
      · change X 3 + Y 3 = X 3 + Y 1 + ((X 3 - X 0))
        linarith only [e1,e2,e3,w0,w2,w3]
      · change X 2 + Y 2 = X 3 + Y 1 + (0)
        linarith only [e1,e2,e3,w0,w2,w3]
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (yh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e1,e2,e3,w0,w1,w2,w3])).elim
  · refine ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3)),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3)),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3)),
        (X 2 - X 0),(X 2 - X 3),X 2,Y 2,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 2 + (-(X 2 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 = X 2 + (-(X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 = X 2 + ((X 2 - X 0) - (X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 = X 2 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change Y 0 = Y 2 + ((X 2 - X 0) + (X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 3 = Y 2 + ((X 2 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 1 = Y 2 + ((X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 2 = Y 2 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 2 + Y 2 + ((X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 + Y 3 = X 2 + Y 2 + ((X 2 - X 0) - (X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 + Y 1 = X 2 + Y 2 + ((X 2 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 + Y 2 = X 2 + Y 2 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
  · refine ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3)),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3)),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3)),
        (X 2 - X 0),(X 2 - X 3),X 2,Y 2,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 2 + (-(X 2 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 = X 2 + (-(X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 = X 2 + ((X 2 - X 0) - (X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 = X 2 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change Y 0 = Y 2 + ((X 2 - X 0) + (X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 3 = Y 2 + ((X 2 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 1 = Y 2 + ((X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change Y 2 = Y 2 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 2 + Y 2 + ((X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 3 + Y 3 = X 2 + Y 2 + ((X 2 - X 0) - (X 2 - X 3))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 1 + Y 1 = X 2 + Y 2 + ((X 2 - X 0))
        linarith only [e1,e2,e3,w0,w1,w2,w3]
      · change X 2 + Y 2 = X 2 + Y 2 + (0)
        linarith only [e1,e2,e3,w0,w1,w2,w3]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
lemma fit1 (X Y : Fin 4 → ℚ) (P Q T : Equiv.Perm (Fin 4))
    (xh : Injective X) (yh : Injective Y)
    (law : ∀ i, X i + Y (Q i) = X (T i) + Y (T i))
    (mv : ∃ i, Q i ≠ i) (sep : P ≠ Q)
    (h : (P 0 = 1 ∧ P 1 = 0 ∧ P 2 = 3 ∧ P 3 = 2 ∧
      X 0 + Y 1 = X 2 + Y 2 ∧
      X 1 + Y 0 = X 3 + Y 3 ∧
      X 2 + Y 3 = X 0 + Y 0 ∧
      X 3 + Y 2 = X 1 + Y 1)) :
    ∃ (e g d : Equiv.Perm (Fin 4)) (a b r v : ℚ),
      (∀ i, X (e i) = r + ![-a,-b,a-b,0] i) ∧
      (∀ i, Y (g i) = v + ![a+b,a,b,0] i) ∧
      (∀ i, X (d i) + Y (d i) = r + v + ![b,a-b,a,0] i) := by
  obtain ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩ := h
  rcases patterns X Y Q T xh yh law mv with
      ⟨q0,q1,q2,q3,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w3⟩|
      ⟨q0,q1,q2,q3,w0,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w1,w2,w3])).elim
  · refine ⟨(Equiv.swap (2:Fin 4) 3),
        (Equiv.swap (2:Fin 4) 3),
        (Equiv.swap (2:Fin 4) 3),
        (X 2 - X 0),(X 2 - X 1),X 2,Y 2,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 2 + (-(X 2 - X 0))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 1 = X 2 + (-(X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 3 = X 2 + ((X 2 - X 0) - (X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 2 = X 2 + (0)
        linarith only [e0,e1,e2,e3,w1,w2,w3]
    · intro i; fin_cases i
      · change Y 0 = Y 2 + ((X 2 - X 0) + (X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change Y 1 = Y 2 + ((X 2 - X 0))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change Y 3 = Y 2 + ((X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change Y 2 = Y 2 + (0)
        linarith only [e0,e1,e2,e3,w1,w2,w3]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 2 + Y 2 + ((X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 1 + Y 1 = X 2 + Y 2 + ((X 2 - X 0) - (X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 3 + Y 3 = X 2 + Y 2 + ((X 2 - X 0))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 2 + Y 2 = X 2 + Y 2 + (0)
        linarith only [e0,e1,e2,e3,w1,w2,w3]
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · refine ⟨(Equiv.swap (2:Fin 4) 3),
        (Equiv.swap (0:Fin 4) 1),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3).trans ((Equiv.swap (0:Fin 4) 2))),
        (X 2 - X 0),(X 2 - X 1),X 2,Y 3,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 2 + (-(X 2 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 1 = X 2 + (-(X 2 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 3 = X 2 + ((X 2 - X 0) - (X 2 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 2 = X 2 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w2]
    · intro i; fin_cases i
      · change Y 1 = Y 3 + ((X 2 - X 0) + (X 2 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change Y 0 = Y 3 + ((X 2 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change Y 2 = Y 3 + ((X 2 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change Y 3 = Y 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w2]
    · intro i; fin_cases i
      · change X 2 + Y 2 = X 2 + Y 3 + ((X 2 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 3 + Y 3 = X 2 + Y 3 + ((X 2 - X 0) - (X 2 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 1 + Y 1 = X 2 + Y 3 + ((X 2 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 0 + Y 0 = X 2 + Y 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w2]
  · exact (yh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · refine ⟨(Equiv.swap (0:Fin 4) 1),
        (Equiv.swap (0:Fin 4) 1),
        (Equiv.swap (0:Fin 4) 1),
        (X 3 - X 1),(X 3 - X 0),X 3,Y 3,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 1 = X 3 + (-(X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 0 = X 3 + (-(X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 2 = X 3 + ((X 3 - X 1) - (X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 3 = X 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w2,w3]
    · intro i; fin_cases i
      · change Y 1 = Y 3 + ((X 3 - X 1) + (X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change Y 0 = Y 3 + ((X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change Y 2 = Y 3 + ((X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change Y 3 = Y 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w2,w3]
    · intro i; fin_cases i
      · change X 1 + Y 1 = X 3 + Y 3 + ((X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 0 + Y 0 = X 3 + Y 3 + ((X 3 - X 1) - (X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 2 + Y 2 = X 3 + Y 3 + ((X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 3 + Y 3 = X 3 + Y 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w2,w3]
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (yh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · refine ⟨(Equiv.swap (0:Fin 4) 1),
        (Equiv.swap (2:Fin 4) 3),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 2).trans ((Equiv.swap (0:Fin 4) 3))),
        (X 3 - X 1),(X 3 - X 0),X 3,Y 2,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 1 = X 3 + (-(X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 0 = X 3 + (-(X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 2 = X 3 + ((X 3 - X 1) - (X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 3 = X 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w3]
    · intro i; fin_cases i
      · change Y 0 = Y 2 + ((X 3 - X 1) + (X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change Y 1 = Y 2 + ((X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change Y 3 = Y 2 + ((X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change Y 2 = Y 2 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w3]
    · intro i; fin_cases i
      · change X 3 + Y 3 = X 3 + Y 2 + ((X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 2 + Y 2 = X 3 + Y 2 + ((X 3 - X 1) - (X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 0 + Y 0 = X 3 + Y 2 + ((X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 1 + Y 1 = X 3 + Y 2 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w3]
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
lemma fit2 (X Y : Fin 4 → ℚ) (P Q T : Equiv.Perm (Fin 4))
    (xh : Injective X) (yh : Injective Y)
    (law : ∀ i, X i + Y (Q i) = X (T i) + Y (T i))
    (mv : ∃ i, Q i ≠ i) (sep : P ≠ Q)
    (h : (P 0 = 1 ∧ P 1 = 0 ∧ P 2 = 3 ∧ P 3 = 2 ∧
      X 0 + Y 1 = X 2 + Y 2 ∧
      X 1 + Y 0 = X 3 + Y 3 ∧
      X 2 + Y 3 = X 1 + Y 1 ∧
      X 3 + Y 2 = X 0 + Y 0)) :
    ∃ (e g d : Equiv.Perm (Fin 4)) (a b r v : ℚ),
      (∀ i, X (e i) = r + ![-a,-b,a-b,0] i) ∧
      (∀ i, Y (g i) = v + ![a+b,a,b,0] i) ∧
      (∀ i, X (d i) + Y (d i) = r + v + ![b,a-b,a,0] i) := by
  obtain ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩ := h
  rcases patterns X Y Q T xh yh law mv with
      ⟨q0,q1,q2,q3,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w3⟩|
      ⟨q0,q1,q2,q3,w0,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w1,w2,w3])).elim
  · refine ⟨(Equiv.swap (2:Fin 4) 3),
        (Equiv.swap (2:Fin 4) 3),
        (Equiv.swap (2:Fin 4) 3),
        (X 2 - X 0),(X 2 - X 1),X 2,Y 2,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 2 + (-(X 2 - X 0))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 1 = X 2 + (-(X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 3 = X 2 + ((X 2 - X 0) - (X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 2 = X 2 + (0)
        linarith only [e0,e1,e2,e3,w1,w2,w3]
    · intro i; fin_cases i
      · change Y 0 = Y 2 + ((X 2 - X 0) + (X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change Y 1 = Y 2 + ((X 2 - X 0))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change Y 3 = Y 2 + ((X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change Y 2 = Y 2 + (0)
        linarith only [e0,e1,e2,e3,w1,w2,w3]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 2 + Y 2 + ((X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 1 + Y 1 = X 2 + Y 2 + ((X 2 - X 0) - (X 2 - X 1))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 3 + Y 3 = X 2 + Y 2 + ((X 2 - X 0))
        linarith only [e0,e1,e2,e3,w1,w2,w3]
      · change X 2 + Y 2 = X 2 + Y 2 + (0)
        linarith only [e0,e1,e2,e3,w1,w2,w3]
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · exact (xh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · refine ⟨(Equiv.refl (Fin 4)),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (0:Fin 4) 1)),
        (Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (1:Fin 4) 3).trans ((Equiv.swap (0:Fin 4) 2))),
        (X 3 - X 0),(X 3 - X 1),X 3,Y 2,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 0 = X 3 + (-(X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 1 = X 3 + (-(X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 2 = X 3 + ((X 3 - X 0) - (X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 3 = X 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w3]
    · intro i; fin_cases i
      · change Y 1 = Y 2 + ((X 3 - X 0) + (X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change Y 0 = Y 2 + ((X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change Y 3 = Y 2 + ((X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change Y 2 = Y 2 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w3]
    · intro i; fin_cases i
      · change X 2 + Y 2 = X 3 + Y 2 + ((X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 3 + Y 3 = X 3 + Y 2 + ((X 3 - X 0) - (X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 1 + Y 1 = X 3 + Y 2 + ((X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w3]
      · change X 0 + Y 0 = X 3 + Y 2 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w3]
  · refine ⟨(Equiv.swap (2:Fin 4) 3).trans ((Equiv.swap (0:Fin 4) 1)),
        (Equiv.refl (Fin 4)),
        (Equiv.swap (1:Fin 4) 3).trans ((Equiv.swap (0:Fin 4) 2)),
        (X 2 - X 1),(X 2 - X 0),X 2,Y 3,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 1 = X 2 + (-(X 2 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 0 = X 2 + (-(X 2 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 3 = X 2 + ((X 2 - X 1) - (X 2 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 2 = X 2 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w2]
    · intro i; fin_cases i
      · change Y 0 = Y 3 + ((X 2 - X 1) + (X 2 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change Y 1 = Y 3 + ((X 2 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change Y 2 = Y 3 + ((X 2 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change Y 3 = Y 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w2]
    · intro i; fin_cases i
      · change X 2 + Y 2 = X 2 + Y 3 + ((X 2 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 3 + Y 3 = X 2 + Y 3 + ((X 2 - X 1) - (X 2 - X 0))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 0 + Y 0 = X 2 + Y 3 + ((X 2 - X 1))
        linarith only [e0,e1,e2,e3,w0,w1,w2]
      · change X 1 + Y 1 = X 2 + Y 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w1,w2]
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · refine ⟨(Equiv.swap (0:Fin 4) 1),
        (Equiv.swap (0:Fin 4) 1),
        (Equiv.refl (Fin 4)),
        (X 3 - X 1),(X 3 - X 0),X 3,Y 3,?_,?_,?_⟩
    · intro i; fin_cases i
      · change X 1 = X 3 + (-(X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 0 = X 3 + (-(X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 2 = X 3 + ((X 3 - X 1) - (X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 3 = X 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w2,w3]
    · intro i; fin_cases i
      · change Y 1 = Y 3 + ((X 3 - X 1) + (X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change Y 0 = Y 3 + ((X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change Y 2 = Y 3 + ((X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change Y 3 = Y 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w2,w3]
    · intro i; fin_cases i
      · change X 0 + Y 0 = X 3 + Y 3 + ((X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 1 + Y 1 = X 3 + Y 3 + ((X 3 - X 1) - (X 3 - X 0))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 2 + Y 2 = X 3 + Y 3 + ((X 3 - X 1))
        linarith only [e0,e1,e2,e3,w0,w2,w3]
      · change X 3 + Y 3 = X 3 + Y 3 + (0)
        linarith only [e0,e1,e2,e3,w0,w2,w3]
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
lemma fit3 (X Y : Fin 4 → ℚ) (P Q T : Equiv.Perm (Fin 4))
    (xh : Injective X) (yh : Injective Y)
    (law : ∀ i, X i + Y (Q i) = X (T i) + Y (T i))
    (mv : ∃ i, Q i ≠ i) (sep : P ≠ Q)
    (h : (P 0 = 1 ∧ P 1 = 2 ∧ P 2 = 3 ∧ P 3 = 0 ∧
      X 0 + Y 1 = X 2 + Y 2 ∧
      X 1 + Y 2 = X 3 + Y 3 ∧
      X 2 + Y 3 = X 0 + Y 0 ∧
      X 3 + Y 0 = X 1 + Y 1)) :
    ∃ (e g d : Equiv.Perm (Fin 4)) (a b r v : ℚ),
      (∀ i, X (e i) = r + ![-a,-b,a-b,0] i) ∧
      (∀ i, Y (g i) = v + ![a+b,a,b,0] i) ∧
      (∀ i, X (d i) + Y (d i) = r + v + ![b,a-b,a,0] i) := by
  obtain ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩ := h
  rcases patterns X Y Q T xh yh law mv with
      ⟨q0,q1,q2,q3,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w3⟩|
      ⟨q0,q1,q2,q3,w0,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w1,w2,w3])).elim
  · exact (yh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w1,w2,w3])).elim
  · exact (yh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (2 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2])).elim
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w3])).elim
  · exact (yh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (yh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w3])).elim
  · exact (yh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (2 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (2 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (yh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
lemma fit4 (X Y : Fin 4 → ℚ) (P Q T : Equiv.Perm (Fin 4))
    (xh : Injective X) (yh : Injective Y)
    (law : ∀ i, X i + Y (Q i) = X (T i) + Y (T i))
    (mv : ∃ i, Q i ≠ i) (sep : P ≠ Q)
    (h : (P 0 = 1 ∧ P 1 = 2 ∧ P 2 = 3 ∧ P 3 = 0 ∧
      X 0 + Y 1 = X 3 + Y 3 ∧
      X 1 + Y 2 = X 0 + Y 0 ∧
      X 2 + Y 3 = X 1 + Y 1 ∧
      X 3 + Y 0 = X 2 + Y 2)) :
    ∃ (e g d : Equiv.Perm (Fin 4)) (a b r v : ℚ),
      (∀ i, X (e i) = r + ![-a,-b,a-b,0] i) ∧
      (∀ i, Y (g i) = v + ![a+b,a,b,0] i) ∧
      (∀ i, X (d i) + Y (d i) = r + v + ![b,a-b,a,0] i) := by
  obtain ⟨p0,p1,p2,p3,e0,e1,e2,e3⟩ := h
  rcases patterns X Y Q T xh yh law mv with
      ⟨q0,q1,q2,q3,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w3⟩|
      ⟨q0,q1,q2,q3,w0,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩|
      ⟨q0,q1,q2,q3,w0,w1,w2,w3⟩
  · exact (yh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (yh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2])).elim
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · apply False.elim
    apply sep
    apply Equiv.ext
    intro i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (yh.ne (show (2 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (yh.ne (show (1 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w3])).elim
  · exact (xh.ne (show (1 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 3 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 2 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim
  · exact (xh.ne (show (0 : Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,e2,e3,w0,w1,w2,w3])).elim

/- For internal labels the chart permits only three distinct output tuples.
Inspect the order of the sum labels, allowing repeated sums. -/
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
lemma contained (a b : ℚ) (q : Fin 4 → ℚ) (f : Equiv.Perm (Fin 4))
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (qi : Injective q)
    (old : ∀ i, q i ∈ Set.range (fun i : Fin 4 => ![a+b,a,b,0] i))
    (law : ∀ i : Fin 4, ![-a,-b,a-b,0] i + q i = ![b,a-b,a,0] (f i)) :
    ∃ c : Fin 3, q = ![ ![a+b,a,b,0], ![a+b,b,0,a], ![a,a+b,0,b] ] c := by
  have hit (i : Fin 4) : q i = a+b ∨ q i = a ∨ q i = b ∨ q i = 0 := by
    obtain ⟨j,e⟩ := old i
    rw [← e]
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨n0,n1,n2,n3,n4,n5,n6⟩ := nz
  have each := four_orders (f 0) (f 1) (f 2) (f 3)
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
  have e0 := law 0
  have e1 := law 1
  have e2 := law 2
  have e3 := law 3
  rcases each with
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = 0 at e3
    refine ⟨0, ?_⟩
    funext i; fin_cases i
    · change q 0 = a + b
      linarith only [e0]
    · change q 1 = a
      linarith only [e1]
    · change q 2 = b
      linarith only [e2]
    · change q 3 = 0
      linarith only [e3]
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = a at e3
    exact (qi.ne (show (1:Fin 4) ≠ 3 by decide) (by linarith only [e1,e3])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = 0 at e3
    exact (qi.ne (show (0:Fin 4) ≠ 1 by decide) (by linarith only [e0,e1])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = a-b at e3
    exact (qi.ne (show (0:Fin 4) ≠ 1 by decide) (by linarith only [e0,e1])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = a at e3
    refine ⟨1, ?_⟩
    funext i; fin_cases i
    · change q 0 = a + b
      linarith only [e0]
    · change q 1 = b
      linarith only [e1]
    · change q 2 = 0
      linarith only [e2]
    · change q 3 = a
      linarith only [e3]
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = a-b at e3
    exact (qi.ne (show (1:Fin 4) ≠ 2 by decide) (by linarith only [e1,e2])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = 0 at e3
    have hi := hit 0
    have qi0 : q 0 = 2*a - b := by linarith only [e0]
    rw [qi0] at hi
    rcases hi with r0|r0|r0|r0
    · refine ⟨0, ?_⟩
      funext i; fin_cases i
      · change q 0 = a + b
        linarith only [e0,r0]
      · change q 1 = a
        linarith only [e1,r0]
      · change q 2 = b
        linarith only [e2]
      · change q 3 = 0
        linarith only [e3]
    · exact (n0 (by linarith only [r0])).elim
    · exact (n0 (by linarith only [r0])).elim
    · exact (n1 (by linarith only [r0])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = a at e3
    have hi := hit 0
    have qi0 : q 0 = 2*a - b := by linarith only [e0]
    rw [qi0] at hi
    rcases hi with r0|r0|r0|r0
    · exact (qi.ne (show (1:Fin 4) ≠ 3 by decide) (by linarith only [e1,e3,r0])).elim
    · exact (n0 (by linarith only [r0])).elim
    · exact (n0 (by linarith only [r0])).elim
    · exact (n1 (by linarith only [r0])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = 0 at e3
    have hi := hit 0
    have qi0 : q 0 = 2*a - b := by linarith only [e0]
    rw [qi0] at hi
    rcases hi with r0|r0|r0|r0
    · exact (qi.ne (show (0:Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,r0])).elim
    · exact (n0 (by linarith only [r0])).elim
    · exact (n0 (by linarith only [r0])).elim
    · exact (n1 (by linarith only [r0])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = b at e3
    have hi := hit 0
    have qi0 : q 0 = 2*a - b := by linarith only [e0]
    rw [qi0] at hi
    rcases hi with r0|r0|r0|r0
    · exact (qi.ne (show (0:Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,r0])).elim
    · exact (n0 (by linarith only [r0])).elim
    · exact (n0 (by linarith only [r0])).elim
    · exact (n1 (by linarith only [r0])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = a at e3
    have hi := hit 0
    have qi0 : q 0 = 2*a - b := by linarith only [e0]
    rw [qi0] at hi
    rcases hi with r0|r0|r0|r0
    · refine ⟨1, ?_⟩
      funext i; fin_cases i
      · change q 0 = a + b
        linarith only [e0,r0]
      · change q 1 = b
        linarith only [e1]
      · change q 2 = 0
        linarith only [e2,r0]
      · change q 3 = a
        linarith only [e3]
    · exact (n0 (by linarith only [r0])).elim
    · exact (n0 (by linarith only [r0])).elim
    · exact (n1 (by linarith only [r0])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = b at e3
    exact (qi.ne (show (1:Fin 4) ≠ 2 by decide) (by linarith only [e1,e2])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = 0 at e3
    exact (qi.ne (show (2:Fin 4) ≠ 3 by decide) (by linarith only [e2,e3])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = a-b at e3
    have hi := hit 0
    have qi0 : q 0 = 2*a := by linarith only [e0]
    rw [qi0] at hi
    rcases hi with r0|r0|r0|r0
    · exact (n0 (by linarith only [r0])).elim
    · exact (n2 (by linarith only [r0])).elim
    · exact (n1 (by linarith only [r0])).elim
    · exact (n2 (by linarith only [r0])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = 0 at e3
    have hi := hit 0
    have qi0 : q 0 = 2*a := by linarith only [e0]
    rw [qi0] at hi
    rcases hi with r0|r0|r0|r0
    · exact (n0 (by linarith only [r0])).elim
    · exact (n2 (by linarith only [r0])).elim
    · exact (n1 (by linarith only [r0])).elim
    · exact (n2 (by linarith only [r0])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = b at e3
    have hi := hit 0
    have qi0 : q 0 = 2*a := by linarith only [e0]
    rw [qi0] at hi
    rcases hi with r0|r0|r0|r0
    · exact (n0 (by linarith only [r0])).elim
    · exact (n2 (by linarith only [r0])).elim
    · exact (n1 (by linarith only [r0])).elim
    · exact (n2 (by linarith only [r0])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = a-b at e3
    have hi := hit 0
    have qi0 : q 0 = 2*a := by linarith only [e0]
    rw [qi0] at hi
    rcases hi with r0|r0|r0|r0
    · exact (n0 (by linarith only [r0])).elim
    · exact (n2 (by linarith only [r0])).elim
    · exact (n1 (by linarith only [r0])).elim
    · exact (n2 (by linarith only [r0])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = b at e3
    exact (qi.ne (show (1:Fin 4) ≠ 3 by decide) (by linarith only [e1,e3])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = a at e3
    exact (qi.ne (show (0:Fin 4) ≠ 3 by decide) (by linarith only [e0,e3])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = a-b at e3
    have hi := hit 1
    have qi1 : q 1 = 2*b := by linarith only [e1]
    rw [qi1] at hi
    rcases hi with r1|r1|r1|r1
    · exact (n0 (by linarith only [r1])).elim
    · exact (qi.ne (show (0:Fin 4) ≠ 1 by decide) (by linarith only [e0,e1,r1])).elim
    · exact (n4 (by linarith only [r1])).elim
    · exact (n4 (by linarith only [r1])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = a at e3
    exact (qi.ne (show (0:Fin 4) ≠ 1 by decide) (by linarith only [e0,e1])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = b at e3
    exact (qi.ne (show (0:Fin 4) ≠ 1 by decide) (by linarith only [e0,e1])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = a-b at e3
    have hi := hit 2
    have qi2 : q 2 = 2*b - a := by linarith only [e2]
    rw [qi2] at hi
    rcases hi with r2|r2|r2|r2
    · exact (n1 (by linarith only [r2])).elim
    · exact (n0 (by linarith only [r2])).elim
    · exact (n0 (by linarith only [r2])).elim
    · refine ⟨2, ?_⟩
      funext i; fin_cases i
      · change q 0 = a
        linarith only [e0]
      · change q 1 = a + b
        linarith only [e1]
      · change q 2 = 0
        linarith only [e2,r2]
      · change q 3 = b
        linarith only [e3,r2]
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = b at e3
    refine ⟨2, ?_⟩
    funext i; fin_cases i
    · change q 0 = a
      linarith only [e0]
    · change q 1 = a + b
      linarith only [e1]
    · change q 2 = 0
      linarith only [e2]
    · change q 3 = b
      linarith only [e3]
/-- Three different matchings of four rows force a parallelogram, in suitable
coordinates based at the matching that meets each of the other two.
Normalize one matching to the diagonal, then choose an ordering in
which the second one is a representative of one of five symmetry classes. -/
lemma affine_form (x y z : Fin 4 → ℚ) (p s : Fin 3 → Equiv.Perm (Fin 4))
    (hx : Injective x) (hy : Injective y)
    (law : ∀ h i, x i + y (p h i) = z (s h i))
    (sep : ∀ h k, (∀ i, p h i = p k i) → h = k) :
    ∃ (e g d : Equiv.Perm (Fin 4)) (a b r v : ℚ),
      (∀ i, x (e i) = r + ![-a,-b,a-b,0] i) ∧
      (∀ i, y (g i) = v + ![a+b,a,b,0] i) ∧
      (∀ i, z (d i) = r + v + ![b,a-b,a,0] i) := by
  let Y := fun i => y (p 0 i)
  let P := fun h => (p h).trans (p 0).symm
  let S := fun h => (s h).trans (s 0).symm
  have hi : Injective Y := hy.comp (p 0).injective
  have l (h : Fin 3) (i : Fin 4) : x i + Y (P h i) = x (S h i) + Y (S h i) := by
    rw [show x (S h i) + Y (S h i) = z (s 0 (S h i)) from law 0 _]
    simpa [Y,P,S] using law h i
  have dif (h k : Fin 3) (ne : h ≠ k) : ∃ i, P h i ≠ P k i := by
    by_contra! hn
    exact ne (sep h k (fun i => (p 0).symm.injective (hn i)))
  have moved (h : Fin 3) (ne : h ≠ 0) : ∃ i, P h i ≠ i := by
    simpa [P] using dif h 0 ne
  obtain ⟨u,hu⟩ := normalize x Y (P 1) (S 1) hx hi (l 1) (moved 1 (by decide))
  let x' := x ∘ u
  let y' := Y ∘ u
  let p' := (u.trans (P 1)).trans u.symm
  let q' := (u.trans (P 2)).trans u.symm
  let t' := (u.trans (S 2)).trans u.symm
  have hq i : x' i + y' (q' i) = x' (t' i) + y' (t' i) := by
    simpa [x',y',t',q'] using l 2 (u i)
  have md : ∃ i, q' i ≠ i := by
    obtain ⟨i,hi'⟩ := moved 2 (by decide)
    exact ⟨u.symm i,by simpa [q'] using u.symm.injective.ne hi'⟩
  have ds : p' ≠ q' := by
    obtain ⟨i,h⟩ := dif 1 2 (by decide)
    exact fun e => h (u.symm.injective (by simpa [p',q'] using DFunLike.congr_fun e (u.symm i)))
  have hp (i j : Fin 4) (e : P 1 (u i) = u j) : p' i = j :=
    (congrArg u.symm e).trans (u.symm_apply_apply _)
  have hs : ∃ (e g d : Equiv.Perm (Fin 4)) (a b r v : ℚ),
      (∀ i, x' (e i) = r + ![-a,-b,a-b,0] i) ∧
      (∀ i, y' (g i) = v + ![a+b,a,b,0] i) ∧
      (∀ i, x' (d i) + y' (d i) = r + v + ![b,a-b,a,0] i) := by
    rcases hu with ⟨p0,p1,p2,p3,h1,h2,h3⟩|⟨p0,p1,p2,p3,h0,h1,h2,h3⟩|⟨p0,p1,p2,p3,h0,h1,h2,h3⟩|⟨p0,p1,p2,p3,h0,h1,h2,h3⟩|⟨p0,p1,p2,p3,h0,h1,h2,h3⟩
    · exact fit0 x' y' p' q' t' (hx.comp u.injective) (hi.comp u.injective) hq md ds
        ⟨hp _ _ p0,hp _ _ p1,hp _ _ p2,hp _ _ p3,h1,h2,h3⟩
    · exact fit1 x' y' p' q' t' (hx.comp u.injective) (hi.comp u.injective) hq md ds
        ⟨hp _ _ p0,hp _ _ p1,hp _ _ p2,hp _ _ p3,h0,h1,h2,h3⟩
    · exact fit2 x' y' p' q' t' (hx.comp u.injective) (hi.comp u.injective) hq md ds
        ⟨hp _ _ p0,hp _ _ p1,hp _ _ p2,hp _ _ p3,h0,h1,h2,h3⟩
    · exact fit3 x' y' p' q' t' (hx.comp u.injective) (hi.comp u.injective) hq md ds
        ⟨hp _ _ p0,hp _ _ p1,hp _ _ p2,hp _ _ p3,h0,h1,h2,h3⟩
    · exact fit4 x' y' p' q' t' (hx.comp u.injective) (hi.comp u.injective) hq md ds
        ⟨hp _ _ p0,hp _ _ p1,hp _ _ p2,hp _ _ p3,h0,h1,h2,h3⟩
  obtain ⟨e,g,d,a,b,r,v,ex,gy,dz⟩ := hs
  refine ⟨e.trans u,(g.trans u).trans (p 0),(d.trans u).trans (s 0),a,b,r,v,ex,gy,?_⟩
  intro i
  exact (law 0 (u (d i))).symm.trans (dz i)

lemma affine_complete :
    ∀ (x y z : Fin 4 → ℚ) (p s : Fin 3 → Equiv.Perm (Fin 4)),
    Injective x → Injective y →
    (∀ h i, x i + y (p h i) = z (s h i)) →
    (∀ h k, (∀ i, p h i = p k i) → h = k) →
    (∀ q t : Equiv.Perm (Fin 4), (∀ i, x i + y (q i) = z (t i)) → ∃ h, p h = q) ∧
    ∃ (e d : Equiv.Perm (Fin 4)) (a b r v : ℚ),
      (∀ i, x (e i) = r + ![-a,-b,a-b,0] i) ∧
      Set.range y = Set.range (fun i : Fin 4 => v + ![a+b,a,b,0] i) ∧
      (∀ i, z (d i) = r + v + ![b,a-b,a,0] i) := by
  intro x y z p s hx hy law sep
  obtain ⟨e,g,d,a,b,r,v,ex,gy,dz⟩ := affine_form x y z p s hx hy law sep
  let A : Fin 4 → ℚ := ![-a,-b,a-b,0]
  let B : Fin 4 → ℚ := ![a+b,a,b,0]
  have xi : Injective A := by
    intro i j he
    exact e.injective (hx ((ex i).trans ((congrArg (r + ·) he).trans (ex j).symm)))
  have yi : Injective B := by
    intro i j he
    exact g.injective (hy ((gy i).trans ((congrArg (v + ·) he).trans (gy j).symm)))
  have nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0 :=
    ⟨xi.ne (show (0:Fin 4) ≠ 1 by decide),xi.ne (show (0:Fin 4) ≠ 2 by decide),
     xi.ne (show (0:Fin 4) ≠ 3 by decide),xi.ne (show (1:Fin 4) ≠ 2 by decide),
     xi.ne (show (1:Fin 4) ≠ 3 by decide),xi.ne (show (2:Fin 4) ≠ 3 by decide),
     yi.ne (show (0:Fin 4) ≠ 3 by decide)⟩
  have colors (q t : Equiv.Perm (Fin 4)) (hq : ∀ i, x i + y (q i) = z (t i)) :
      ∃ c : Fin 3, (fun i => y (q (e i)) - v) =
        ![ ![a+b,a,b,0], ![a+b,b,0,a], ![a,a+b,0,b] ] c := by
    let f := (e.trans t).trans d.symm
    apply contained a b _ f nz
    · intro i j h
      exact e.injective (q.injective (hy (sub_left_inj.mp h)))
    · intro i
      obtain ⟨j,hj⟩ := g.surjective (q (e i))
      exact ⟨j,by dsimp; rw [← hj,gy]; exact (add_sub_cancel_left _ _).symm⟩
    · intro i
      have ht := hq (e i)
      have eh : d (f i) = t (e i) := by simp [f]
      rw [← eh] at ht
      linarith only [ht,ex i,dz (f i)]
  constructor
  · choose tag htag using fun h => colors (p h) (s h) (law h)
    have inj : Injective tag := by
      intro h k he
      apply sep
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact hy (sub_left_inj.mp (congrFun ((htag h).trans (he.symm ▸ (htag k).symm)) j))
    intro q t hq
    obtain ⟨c,ec⟩ := colors q t hq
    obtain ⟨h,rfl⟩ := Finite.surjective_of_injective inj c
    refine ⟨h,Equiv.ext (fun i => ?_)⟩
    obtain ⟨j,rfl⟩ := e.surjective i
    exact hy (sub_left_inj.mp (congrFun ((htag h).trans ec.symm) j))
  · refine ⟨e,d,a,b,r,v,ex,?_,dz⟩
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := g.surjective i
      exact ⟨j,(gy j).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨g i,gy i⟩

/-!
## Reflected outside labels

The digits in a branch name specify the permutation f of Z in row order.
Each row uses qᵢ = Z(f(i)) − X(i). The four q's must be distinct, one
must lie outside Y, and every such output has t - 2q in the missing part
of Y. Split the last rule only where a row can fall outside Y. Most
permutations are ruled out by duplicate outputs or containment. For each
survivor the equations below restrict t/b to one or two rationals.
-/
set_option maxHeartbeats 900000 in
lemma branch1023 (a b t : ℚ)
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (inj : 2*a - b ≠ 2*b ∧ 2*a - b ≠ b ∧ 2*a - b ≠ 0 ∧ 2*b ≠ b ∧ 2*b ≠ 0 ∧ b ≠ 0)
    (esc : ¬((2*a - b = a + b ∨ 2*a - b = a ∨ 2*a - b = b ∨ 2*a - b = 0) ∧
      (2*b = a + b ∨ 2*b = a ∨ 2*b = b ∨ 2*b = 0) ∧
      (b = a + b ∨ b = a ∨ b = b ∨ b = 0) ∧
      (0 = a + b ∨ 0 = a ∨ 0 = b ∨ (0:ℚ) = 0)))
    (hit : ∀ u : ℚ, (u = 2*a - b ∨ u = 2*b ∨ u = b ∨ u = 0) →
      (u = a + b ∨ u = a ∨ u = b ∨ u = 0) ∨
        ((t - 2*u = a + b ∨ t - 2*u = a ∨ t - 2*u = b ∨ t - 2*u = 0) ∧ t - 2*u ≠ 2*a - b ∧ t - 2*u ≠ 2*b ∧ t - 2*u ≠ b ∧ t - 2*u ≠ 0)) :
    4*t = 21*b ∨ 4*t = 27*b := by
  obtain ⟨_h0,_h1,_h2,_h3,_h4,_h5,_ap⟩ := nz
  obtain ⟨d0,_d1,_d2,_d3,_d4,_d5⟩ := inj
  rcases hit (2*a - b) (Or.inl rfl) with
      (h0|h0|h0|h0)|⟨(h0|h0|h0|h0),n00,n01,n02,n03⟩
  · exfalso
    apply esc
    refine ⟨Or.inl (by linarith only [h0]), ?_⟩
    refine ⟨Or.inr (Or.inl (by linarith only [h0])), ?_⟩
    refine ⟨Or.inr (Or.inr (Or.inl (rfl))), ?_⟩
    exact Or.inr (Or.inr (Or.inr ((rfl))))
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h1 (by linarith only [h0])).elim
  · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
        (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
    · exact (_h0 (by linarith only [h1])).elim
    · exact (n00 (by linarith only [h0,h1])).elim
    · exact (_h4 (by linarith only [h1])).elim
    · exact (_h4 (by linarith only [h1])).elim
    · exact (d0 (by linarith only [h0,h1])).elim
    · left; linarith only [h0,h1]
    · exact (n12 h1).elim
    · exact (n13 h1).elim
  · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
        (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
    · exact (_h0 (by linarith only [h1])).elim
    · exact (n01 (by linarith only [h0,h1])).elim
    · exact (_h4 (by linarith only [h1])).elim
    · exact (_h4 (by linarith only [h1])).elim
    · right; linarith only [h0,h1]
    · exact (d0 (by linarith only [h0,h1])).elim
    · exact (n12 h1).elim
    · exact (n13 h1).elim
  · exact (n02 h0).elim
  · exact (n03 h0).elim

set_option maxHeartbeats 900000 in
lemma branch1032 (a b t : ℚ)
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (inj : 2*a - b ≠ 2*b ∧ 2*a - b ≠ b - a ∧ 2*a - b ≠ a ∧ 2*b ≠ b - a ∧ 2*b ≠ a ∧ b - a ≠ a)
    (_esc : ¬((2*a - b = a + b ∨ 2*a - b = a ∨ 2*a - b = b ∨ 2*a - b = 0) ∧
      (2*b = a + b ∨ 2*b = a ∨ 2*b = b ∨ 2*b = 0) ∧
      (b - a = a + b ∨ b - a = a ∨ b - a = b ∨ b - a = 0) ∧
      (a = a + b ∨ a = a ∨ a = b ∨ a = 0)))
    (hit : ∀ u : ℚ, (u = 2*a - b ∨ u = 2*b ∨ u = b - a ∨ u = a) →
      (u = a + b ∨ u = a ∨ u = b ∨ u = 0) ∨
        ((t - 2*u = a + b ∨ t - 2*u = a ∨ t - 2*u = b ∨ t - 2*u = 0) ∧ t - 2*u ≠ 2*a - b ∧ t - 2*u ≠ 2*b ∧ t - 2*u ≠ b - a ∧ t - 2*u ≠ a)) :
    False := by
  obtain ⟨_h0,_h1,_h2,_h3,_h4,_h5,_ap⟩ := nz
  obtain ⟨d0,_d1,_d2,_d3,d4,_d5⟩ := inj
  rcases hit (2*a - b) (Or.inl rfl) with
      (h0|h0|h0|h0)|⟨(h0|h0|h0|h0),n00,n01,n02,n03⟩
  · exact (d4 (by linarith only [h0])).elim
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h1 (by linarith only [h0])).elim
  · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
        (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
    · exact (_h0 (by linarith only [h1])).elim
    · exact (d4 (by linarith only [h1])).elim
    · exact (_h4 (by linarith only [h1])).elim
    · exact (_h4 (by linarith only [h1])).elim
    · exact (d0 (by linarith only [h0,h1])).elim
    · exact (n13 h1).elim
    · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
          (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (n23 h2).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
    · exact (_h0 (by linarith only [h0,h1])).elim
  · exact (n03 h0).elim
  · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
        (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
    · exact (_h0 (by linarith only [h1])).elim
    · exact (d4 (by linarith only [h1])).elim
    · exact (_h4 (by linarith only [h1])).elim
    · exact (_h4 (by linarith only [h1])).elim
    · exact (d4 (by linarith only [h0,h1])).elim
    · exact (n13 h1).elim
    · exact (d0 (by linarith only [h0,h1])).elim
    · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
          (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (n23 h2).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
  · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
        (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
    · exact (_h0 (by linarith only [h1])).elim
    · exact (d4 (by linarith only [h1])).elim
    · exact (_h4 (by linarith only [h1])).elim
    · exact (_h4 (by linarith only [h1])).elim
    · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
          (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h2])).elim
      · exact (_h0 (by linarith only [h0,h2])).elim
      · exact (n23 h2).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
    · exact (n13 h1).elim
    · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
          (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h2])).elim
      · exact (_h0 (by linarith only [h0,h2])).elim
      · exact (n23 h2).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
      · exact (_h0 (by linarith only [h0,h1,h2])).elim
    · exact (d0 (by linarith only [h0,h1])).elim

set_option maxHeartbeats 900000 in
lemma branch1203 (a b t : ℚ)
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (inj : 2*a - b ≠ a + b ∧ 2*a - b ≠ 2*b - a ∧ 2*a - b ≠ 0 ∧ a + b ≠ 2*b - a ∧ a + b ≠ 0 ∧ 2*b - a ≠ 0)
    (_esc : ¬((2*a - b = a + b ∨ 2*a - b = a ∨ 2*a - b = b ∨ 2*a - b = 0) ∧
      (a + b = a + b ∨ a + b = a ∨ a + b = b ∨ a + b = 0) ∧
      (2*b - a = a + b ∨ 2*b - a = a ∨ 2*b - a = b ∨ 2*b - a = 0) ∧
      (0 = a + b ∨ 0 = a ∨ 0 = b ∨ (0:ℚ) = 0)))
    (hit : ∀ u : ℚ, (u = 2*a - b ∨ u = a + b ∨ u = 2*b - a ∨ u = 0) →
      (u = a + b ∨ u = a ∨ u = b ∨ u = 0) ∨
        ((t - 2*u = a + b ∨ t - 2*u = a ∨ t - 2*u = b ∨ t - 2*u = 0) ∧ t - 2*u ≠ 2*a - b ∧ t - 2*u ≠ a + b ∧ t - 2*u ≠ 2*b - a ∧ t - 2*u ≠ 0)) :
    False := by
  obtain ⟨_h0,_h1,_h2,_h3,_h4,_h5,_ap⟩ := nz
  obtain ⟨d0,_d1,_d2,_d3,_d4,_d5⟩ := inj
  rcases hit (2*a - b) (Or.inl rfl) with
      (h0|h0|h0|h0)|⟨(h0|h0|h0|h0),n00,n01,n02,n03⟩
  · exact (d0 (by linarith only [h0])).elim
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h1 (by linarith only [h0])).elim
  · exact (n01 h0).elim
  · rcases hit (2*b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (d0 (by linarith only [h2])).elim
    · exact (n21 h2).elim
    · exact (_h0 (by linarith only [h0,h2])).elim
    · exact (_h0 (by linarith only [h0,h2])).elim
    · exact (n23 h2).elim
  · rcases hit (2*b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (d0 (by linarith only [h2])).elim
    · exact (n21 h2).elim
    · exact (_h0 (by linarith only [h0,h2])).elim
    · exact (_h0 (by linarith only [h0,h2])).elim
    · exact (n23 h2).elim
  · exact (n03 h0).elim

set_option maxHeartbeats 900000 in
lemma branch1230 (a b t : ℚ)
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (inj : 2*a - b ≠ a + b ∧ 2*a - b ≠ b - a ∧ 2*a - b ≠ b ∧ a + b ≠ b - a ∧ a + b ≠ b ∧ b - a ≠ b)
    (_esc : ¬((2*a - b = a + b ∨ 2*a - b = a ∨ 2*a - b = b ∨ 2*a - b = 0) ∧
      (a + b = a + b ∨ a + b = a ∨ a + b = b ∨ a + b = 0) ∧
      (b - a = a + b ∨ b - a = a ∨ b - a = b ∨ b - a = 0) ∧
      (b = a + b ∨ b = a ∨ b = b ∨ b = 0)))
    (hit : ∀ u : ℚ, (u = 2*a - b ∨ u = a + b ∨ u = b - a ∨ u = b) →
      (u = a + b ∨ u = a ∨ u = b ∨ u = 0) ∨
        ((t - 2*u = a + b ∨ t - 2*u = a ∨ t - 2*u = b ∨ t - 2*u = 0) ∧ t - 2*u ≠ 2*a - b ∧ t - 2*u ≠ a + b ∧ t - 2*u ≠ b - a ∧ t - 2*u ≠ b)) :
    7*t = 6*b ∨ 5*t = 6*b := by
  obtain ⟨_h0,_h1,_h2,_h3,_h4,_h5,_ap⟩ := nz
  obtain ⟨d0,d1,_d2,_d3,_d4,_d5⟩ := inj
  rcases hit (2*a - b) (Or.inl rfl) with
      (h0|h0|h0|h0)|⟨(h0|h0|h0|h0),n00,n01,n02,n03⟩
  · exact (d0 (by linarith only [h0])).elim
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h1 (by linarith only [h0])).elim
  · exact (n01 h0).elim
  · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (n21 h2).elim
    · exact (d1 (by linarith only [h0,h2])).elim
    · exact (n23 h2).elim
    · left; linarith only [h0,h2]
  · exact (n03 h0).elim
  · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (n21 h2).elim
    · right; linarith only [h0,h2]
    · exact (n23 h2).elim
    · exact (d1 (by linarith only [h0,h2])).elim

set_option maxHeartbeats 900000 in
lemma branch1302 (a b t : ℚ)
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (inj : 2*a - b ≠ b ∧ 2*a - b ≠ 2*b - a ∧ 2*a - b ≠ a ∧ b ≠ 2*b - a ∧ b ≠ a ∧ 2*b - a ≠ a)
    (esc : ¬((2*a - b = a + b ∨ 2*a - b = a ∨ 2*a - b = b ∨ 2*a - b = 0) ∧
      (b = a + b ∨ b = a ∨ b = b ∨ b = 0) ∧
      (2*b - a = a + b ∨ 2*b - a = a ∨ 2*b - a = b ∨ 2*b - a = 0) ∧
      (a = a + b ∨ a = a ∨ a = b ∨ a = 0)))
    (hit : ∀ u : ℚ, (u = 2*a - b ∨ u = b ∨ u = 2*b - a ∨ u = a) →
      (u = a + b ∨ u = a ∨ u = b ∨ u = 0) ∨
        ((t - 2*u = a + b ∨ t - 2*u = a ∨ t - 2*u = b ∨ t - 2*u = 0) ∧ t - 2*u ≠ 2*a - b ∧ t - 2*u ≠ b ∧ t - 2*u ≠ 2*b - a ∧ t - 2*u ≠ a)) :
    7*t = 18*b ∨ 5*t = 18*b := by
  obtain ⟨_h0,_h1,_h2,_h3,_h4,_h5,_ap⟩ := nz
  obtain ⟨_d0,_d1,_d2,_d3,_d4,_d5⟩ := inj
  rcases hit (2*a - b) (Or.inl rfl) with
      (h0|h0|h0|h0)|⟨(h0|h0|h0|h0),n00,n01,n02,n03⟩
  · exfalso
    apply esc
    refine ⟨Or.inl (by linarith only [h0]), ?_⟩
    refine ⟨Or.inr (Or.inr (Or.inl (rfl))), ?_⟩
    refine ⟨Or.inr (Or.inr (Or.inr ((by linarith only [h0])))), ?_⟩
    exact Or.inr (Or.inl (rfl))
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h1 (by linarith only [h0])).elim
  · rcases hit (2*b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (n00 (by linarith only [h0,h2])).elim
    · exact (_h0 (by linarith only [h0,h2])).elim
    · exact (n23 h2).elim
    · exact (n21 h2).elim
    · left; linarith only [h0,h2]
  · exact (n03 h0).elim
  · exact (n01 h0).elim
  · rcases hit (2*b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (n02 (by linarith only [h0,h2])).elim
    · right; linarith only [h0,h2]
    · exact (n23 h2).elim
    · exact (n21 h2).elim
    · exact (_h0 (by linarith only [h0,h2])).elim

set_option maxHeartbeats 900000 in
lemma branch2031 (a b t : ℚ)
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (inj : 2*a ≠ 2*b ∧ 2*a ≠ b - a ∧ 2*a ≠ a - b ∧ 2*b ≠ b - a ∧ 2*b ≠ a - b ∧ b - a ≠ a - b)
    (_esc : ¬((2*a = a + b ∨ 2*a = a ∨ 2*a = b ∨ 2*a = 0) ∧
      (2*b = a + b ∨ 2*b = a ∨ 2*b = b ∨ 2*b = 0) ∧
      (b - a = a + b ∨ b - a = a ∨ b - a = b ∨ b - a = 0) ∧
      (a - b = a + b ∨ a - b = a ∨ a - b = b ∨ a - b = 0)))
    (hit : ∀ u : ℚ, (u = 2*a ∨ u = 2*b ∨ u = b - a ∨ u = a - b) →
      (u = a + b ∨ u = a ∨ u = b ∨ u = 0) ∨
        ((t - 2*u = a + b ∨ t - 2*u = a ∨ t - 2*u = b ∨ t - 2*u = 0) ∧ t - 2*u ≠ 2*a ∧ t - 2*u ≠ 2*b ∧ t - 2*u ≠ b - a ∧ t - 2*u ≠ a - b)) :
    False := by
  obtain ⟨_h0,_h1,_h2,_h3,_h4,_h5,_ap⟩ := nz
  obtain ⟨_d0,d1,_d2,_d3,_d4,_d5⟩ := inj
  rcases hit (2*a) (Or.inl rfl) with
      (h0|h0|h0|h0)|⟨(h0|h0|h0|h0),n00,n01,n02,n03⟩
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h2 (by linarith only [h0])).elim
  · exact (_h1 (by linarith only [h0])).elim
  · exact (_h2 (by linarith only [h0])).elim
  · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (d1 (by linarith only [h0,h2])).elim
    · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
          (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
      · exact (_h0 (by linarith only [h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
    · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
          (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
      · exact (_h0 (by linarith only [h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
    · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
          (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
      · exact (_h0 (by linarith only [h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
  · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (_h1 (by linarith only [h0,h2])).elim
    · exact (d1 (by linarith only [h0,h2])).elim
    · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
          (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
      · exact (_h0 (by linarith only [h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
    · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
          (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
      · exact (_h0 (by linarith only [h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
  · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
          (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
      · exact (_h0 (by linarith only [h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
    · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
          (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
      · exact (_h0 (by linarith only [h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
    · exact (d1 (by linarith only [h0,h2])).elim
    · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
          (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
      · exact (_h0 (by linarith only [h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
  · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
          (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
      · exact (_h0 (by linarith only [h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
    · rcases hit (2*b) (Or.inr (Or.inl rfl)) with
          (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
      · exact (_h0 (by linarith only [h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h2,h1])).elim
      · exact (_h0 (by linarith only [h0,h1])).elim
    · exact (_h1 (by linarith only [h0,h2])).elim
    · exact (d1 (by linarith only [h0,h2])).elim

set_option maxHeartbeats 900000 in
lemma branch2103 (a b t : ℚ)
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (inj : 2*a ≠ a ∧ 2*a ≠ 2*b - a ∧ 2*a ≠ 0 ∧ a ≠ 2*b - a ∧ a ≠ 0 ∧ 2*b - a ≠ 0)
    (_esc : ¬((2*a = a + b ∨ 2*a = a ∨ 2*a = b ∨ 2*a = 0) ∧
      (a = a + b ∨ a = a ∨ a = b ∨ a = 0) ∧
      (2*b - a = a + b ∨ 2*b - a = a ∨ 2*b - a = b ∨ 2*b - a = 0) ∧
      (0 = a + b ∨ 0 = a ∨ 0 = b ∨ (0:ℚ) = 0)))
    (hit : ∀ u : ℚ, (u = 2*a ∨ u = a ∨ u = 2*b - a ∨ u = 0) →
      (u = a + b ∨ u = a ∨ u = b ∨ u = 0) ∨
        ((t - 2*u = a + b ∨ t - 2*u = a ∨ t - 2*u = b ∨ t - 2*u = 0) ∧ t - 2*u ≠ 2*a ∧ t - 2*u ≠ a ∧ t - 2*u ≠ 2*b - a ∧ t - 2*u ≠ 0)) :
    7*t = 27*b ∨ 5*t = 21*b := by
  obtain ⟨_h0,_h1,_h2,_h3,_h4,_h5,_ap⟩ := nz
  obtain ⟨_d0,d1,_d2,_d3,_d4,d5⟩ := inj
  rcases hit (2*a) (Or.inl rfl) with
      (h0|h0|h0|h0)|⟨(h0|h0|h0|h0),n00,n01,n02,n03⟩
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h2 (by linarith only [h0])).elim
  · exact (_h1 (by linarith only [h0])).elim
  · exact (_h2 (by linarith only [h0])).elim
  · rcases hit (2*b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (d5 (by linarith only [h2])).elim
    · exact (d1 (by linarith only [h0,h2])).elim
    · exact (n21 h2).elim
    · left; linarith only [h0,h2]
    · exact (n23 h2).elim
  · exact (n01 h0).elim
  · rcases hit (2*b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (d5 (by linarith only [h2])).elim
    · right; linarith only [h0,h2]
    · exact (n21 h2).elim
    · exact (d1 (by linarith only [h0,h2])).elim
    · exact (n23 h2).elim
  · exact (n03 h0).elim

set_option maxHeartbeats 900000 in
lemma branch2130 (a b t : ℚ)
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (inj : 2*a ≠ a ∧ 2*a ≠ b - a ∧ 2*a ≠ b ∧ a ≠ b - a ∧ a ≠ b ∧ b - a ≠ b)
    (_esc : ¬((2*a = a + b ∨ 2*a = a ∨ 2*a = b ∨ 2*a = 0) ∧
      (a = a + b ∨ a = a ∨ a = b ∨ a = 0) ∧
      (b - a = a + b ∨ b - a = a ∨ b - a = b ∨ b - a = 0) ∧
      (b = a + b ∨ b = a ∨ b = b ∨ b = 0)))
    (hit : ∀ u : ℚ, (u = 2*a ∨ u = a ∨ u = b - a ∨ u = b) →
      (u = a + b ∨ u = a ∨ u = b ∨ u = 0) ∨
        ((t - 2*u = a + b ∨ t - 2*u = a ∨ t - 2*u = b ∨ t - 2*u = 0) ∧ t - 2*u ≠ 2*a ∧ t - 2*u ≠ a ∧ t - 2*u ≠ b - a ∧ t - 2*u ≠ b)) :
    7*t = 12*b ∨ 5*t = 12*b := by
  obtain ⟨_h0,_h1,_h2,_h3,_h4,_h5,_ap⟩ := nz
  obtain ⟨_d0,d1,_d2,_d3,_d4,_d5⟩ := inj
  rcases hit (2*a) (Or.inl rfl) with
      (h0|h0|h0|h0)|⟨(h0|h0|h0|h0),n00,n01,n02,n03⟩
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h2 (by linarith only [h0])).elim
  · exact (_h1 (by linarith only [h0])).elim
  · exact (_h2 (by linarith only [h0])).elim
  · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (d1 (by linarith only [h0,h2])).elim
    · exact (n21 h2).elim
    · exact (n23 h2).elim
    · left; linarith only [h0,h2]
  · exact (n01 h0).elim
  · exact (n03 h0).elim
  · rcases hit (b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h2 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · right; linarith only [h0,h2]
    · exact (n21 h2).elim
    · exact (n23 h2).elim
    · exact (d1 (by linarith only [h0,h2])).elim

set_option maxHeartbeats 900000 in
lemma branch2301 (a b t : ℚ)
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (inj : 2*a ≠ b ∧ 2*a ≠ 2*b - a ∧ 2*a ≠ a - b ∧ b ≠ 2*b - a ∧ b ≠ a - b ∧ 2*b - a ≠ a - b)
    (_esc : ¬((2*a = a + b ∨ 2*a = a ∨ 2*a = b ∨ 2*a = 0) ∧
      (b = a + b ∨ b = a ∨ b = b ∨ b = 0) ∧
      (2*b - a = a + b ∨ 2*b - a = a ∨ 2*b - a = b ∨ 2*b - a = 0) ∧
      (a - b = a + b ∨ a - b = a ∨ a - b = b ∨ a - b = 0)))
    (hit : ∀ u : ℚ, (u = 2*a ∨ u = b ∨ u = 2*b - a ∨ u = a - b) →
      (u = a + b ∨ u = a ∨ u = b ∨ u = 0) ∨
        ((t - 2*u = a + b ∨ t - 2*u = a ∨ t - 2*u = b ∨ t - 2*u = 0) ∧ t - 2*u ≠ 2*a ∧ t - 2*u ≠ b ∧ t - 2*u ≠ 2*b - a ∧ t - 2*u ≠ a - b)) :
    False := by
  obtain ⟨_h0,_h1,_h2,_h3,_h4,_h5,_ap⟩ := nz
  obtain ⟨_d0,d1,_d2,_d3,d4,_d5⟩ := inj
  rcases hit (2*a) (Or.inl rfl) with
      (h0|h0|h0|h0)|⟨(h0|h0|h0|h0),n00,n01,n02,n03⟩
  · exact (_h0 (by linarith only [h0])).elim
  · exact (_h2 (by linarith only [h0])).elim
  · exact (_h1 (by linarith only [h0])).elim
  · exact (_h2 (by linarith only [h0])).elim
  · rcases hit (2*b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (d4 (by linarith only [h2])).elim
    · exact (d1 (by linarith only [h0,h2])).elim
    · exact (_h1 (by linarith only [h0,h2])).elim
    · exact (n21 h2).elim
    · rcases hit (a - b) (Or.inr (Or.inr (Or.inr rfl))) with
          (h3|h3|h3|h3)|⟨(h3|h3|h3|h3),n30,n31,n32,n33⟩
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h3])).elim
      · exact (_h0 (by linarith only [h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (n31 h3).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
  · rcases hit (2*b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (d4 (by linarith only [h2])).elim
    · rcases hit (a - b) (Or.inr (Or.inr (Or.inr rfl))) with
          (h3|h3|h3|h3)|⟨(h3|h3|h3|h3),n30,n31,n32,n33⟩
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (n31 h3).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
    · exact (d1 (by linarith only [h0,h2])).elim
    · exact (n21 h2).elim
    · rcases hit (a - b) (Or.inr (Or.inr (Or.inr rfl))) with
          (h3|h3|h3|h3)|⟨(h3|h3|h3|h3),n30,n31,n32,n33⟩
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h3])).elim
      · exact (_h0 (by linarith only [h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (n31 h3).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
  · exact (n01 h0).elim
  · rcases hit (2*b - a) (Or.inr (Or.inr (Or.inl rfl))) with
        (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
    · exact (_h1 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h2])).elim
    · exact (d4 (by linarith only [h2])).elim
    · exact (_h0 (by linarith only [h0,h2])).elim
    · rcases hit (a - b) (Or.inr (Or.inr (Or.inr rfl))) with
          (h3|h3|h3|h3)|⟨(h3|h3|h3|h3),n30,n31,n32,n33⟩
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
      · exact (n31 h3).elim
      · exact (_h0 (by linarith only [h0,h2,h3])).elim
    · exact (n21 h2).elim
    · exact (d1 (by linarith only [h0,h2])).elim

set_option maxHeartbeats 900000 in
lemma branch3021 (a b t : ℚ)
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (inj : a ≠ 2*b ∧ a ≠ b ∧ a ≠ a - b ∧ 2*b ≠ b ∧ 2*b ≠ a - b ∧ b ≠ a - b)
    (_esc : ¬((a = a + b ∨ a = a ∨ a = b ∨ a = 0) ∧
      (2*b = a + b ∨ 2*b = a ∨ 2*b = b ∨ 2*b = 0) ∧
      (b = a + b ∨ b = a ∨ b = b ∨ b = 0) ∧
      (a - b = a + b ∨ a - b = a ∨ a - b = b ∨ a - b = 0)))
    (hit : ∀ u : ℚ, (u = a ∨ u = 2*b ∨ u = b ∨ u = a - b) →
      (u = a + b ∨ u = a ∨ u = b ∨ u = 0) ∨
        ((t - 2*u = a + b ∨ t - 2*u = a ∨ t - 2*u = b ∨ t - 2*u = 0) ∧ t - 2*u ≠ a ∧ t - 2*u ≠ 2*b ∧ t - 2*u ≠ b ∧ t - 2*u ≠ a - b)) :
    1*t = 12*b ∨ 1*t = 4*b := by
  obtain ⟨_h0,_h1,_h2,_h3,_h4,_h5,_ap⟩ := nz
  obtain ⟨d0,_d1,_d2,_d3,d4,_d5⟩ := inj
  rcases hit (2*b) (Or.inr (Or.inl rfl)) with
      (h1|h1|h1|h1)|⟨(h1|h1|h1|h1),n10,n11,n12,n13⟩
  · exact (_h0 (by linarith only [h1])).elim
  · exact (d0 (by linarith only [h1])).elim
  · exact (_h4 (by linarith only [h1])).elim
  · exact (_h4 (by linarith only [h1])).elim
  · rcases hit (a - b) (Or.inr (Or.inr (Or.inr rfl))) with
        (h3|h3|h3|h3)|⟨(h3|h3|h3|h3),n30,n31,n32,n33⟩
    · exact (_h4 (by linarith only [h3])).elim
    · exact (_h4 (by linarith only [h3])).elim
    · exact (d0 (by linarith only [h3])).elim
    · exact (_h0 (by linarith only [h3])).elim
    · exact (d4 (by linarith only [h1,h3])).elim
    · exact (n30 h3).elim
    · exact (n32 h3).elim
    · left; linarith only [h1,h3]
  · exact (n10 h1).elim
  · exact (n12 h1).elim
  · right; linarith only [h1]

set_option maxHeartbeats 900000 in
lemma branch3201 (a b t : ℚ)
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (inj : a ≠ a + b ∧ a ≠ 2*b - a ∧ a ≠ a - b ∧ a + b ≠ 2*b - a ∧ a + b ≠ a - b ∧ 2*b - a ≠ a - b)
    (esc : ¬((a = a + b ∨ a = a ∨ a = b ∨ a = 0) ∧
      (a + b = a + b ∨ a + b = a ∨ a + b = b ∨ a + b = 0) ∧
      (2*b - a = a + b ∨ 2*b - a = a ∨ 2*b - a = b ∨ 2*b - a = 0) ∧
      (a - b = a + b ∨ a - b = a ∨ a - b = b ∨ a - b = 0)))
    (hit : ∀ u : ℚ, (u = a ∨ u = a + b ∨ u = 2*b - a ∨ u = a - b) →
      (u = a + b ∨ u = a ∨ u = b ∨ u = 0) ∨
        ((t - 2*u = a + b ∨ t - 2*u = a ∨ t - 2*u = b ∨ t - 2*u = 0) ∧ t - 2*u ≠ a ∧ t - 2*u ≠ a + b ∧ t - 2*u ≠ 2*b - a ∧ t - 2*u ≠ a - b)) :
    2*t = 3*b := by
  obtain ⟨_h0,_h1,_h2,_h3,_h4,_h5,_ap⟩ := nz
  obtain ⟨_d0,_d1,_d2,_d3,_d4,d5⟩ := inj
  rcases hit (2*b - a) (Or.inr (Or.inr (Or.inl rfl))) with
      (h2|h2|h2|h2)|⟨(h2|h2|h2|h2),n20,n21,n22,n23⟩
  · exact (_h1 (by linarith only [h2])).elim
  · exact (_h0 (by linarith only [h2])).elim
  · exact (_h0 (by linarith only [h2])).elim
  · exfalso
    apply esc
    refine ⟨Or.inr (Or.inl (rfl)), ?_⟩
    refine ⟨Or.inl (rfl), ?_⟩
    refine ⟨Or.inr (Or.inr (Or.inr ((by linarith only [h2])))), ?_⟩
    exact Or.inr (Or.inr (Or.inl (by linarith only [h2])))
  · exact (n21 h2).elim
  · exact (n20 h2).elim
  · rcases hit (a - b) (Or.inr (Or.inr (Or.inr rfl))) with
        (h3|h3|h3|h3)|⟨(h3|h3|h3|h3),n30,n31,n32,n33⟩
    · exact (_h4 (by linarith only [h3])).elim
    · exact (_h4 (by linarith only [h3])).elim
    · exact (n23 (by linarith only [h2,h3])).elim
    · exact (_h0 (by linarith only [h3])).elim
    · exact (n31 h3).elim
    · exact (n30 h3).elim
    · exact (d5 (by linarith only [h2,h3])).elim
    · linarith only [h2,h3]
  · rcases hit (a - b) (Or.inr (Or.inr (Or.inr rfl))) with
        (h3|h3|h3|h3)|⟨(h3|h3|h3|h3),n30,n31,n32,n33⟩
    · exact (_h4 (by linarith only [h3])).elim
    · exact (_h4 (by linarith only [h3])).elim
    · exact (n22 (by linarith only [h2,h3])).elim
    · exact (_h0 (by linarith only [h3])).elim
    · exact (n31 h3).elim
    · exact (n30 h3).elim
    · linarith only [h2,h3]
    · exact (d5 (by linarith only [h2,h3])).elim

/- The row of the table records the denominator, numerator and permutation.
The 13 ratios are pairwise distinct, as checked by cross multiplication in
`reflected_rigid`. No completeness assertion for the converse is needed. -/
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
lemma readout (a b t : ℚ) (q : Fin 4 → ℚ) (f : Equiv.Perm (Fin 4))
    (nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0)
    (qi : Injective q) (out : ∃ i, q i ∉ Set.range (fun i : Fin 4 => ![a+b,a,b,0] i))
    (law : ∀ i : Fin 4, ![-a,-b,a-b,0] i + q i = ![b,a-b,a,0] (f i))
    (hit : ∀ i, q i ∉ Set.range (fun i : Fin 4 => ![a+b,a,b,0] i) →
      t - 2*q i ∈ Set.range (fun i : Fin 4 => ![a+b,a,b,0] i) ∧
      t - 2*q i ∉ Set.range q) :
    ∃ c : Fin 13, (![ 4, 4, 7, 5, 7, 5, 7, 5, 7, 5, 1, 1, 2 ] : Fin 13 → ℚ) c * t =
        (![ 21, 27, 6, 6, 18, 18, 27, 21, 12, 12, 12, 4, 3 ] : Fin 13 → ℚ) c * b ∧
        (f : Fin 4 → Fin 4) = (![ ![ 1, 0, 2, 3 ], ![ 1, 0, 2, 3 ], ![ 1, 2, 3, 0 ], ![ 1, 2, 3, 0 ], ![ 1, 3, 0, 2 ], ![ 1, 3, 0, 2 ], ![ 2, 1, 0, 3 ], ![ 2, 1, 0, 3 ], ![ 2, 1, 3, 0 ], ![ 2, 1, 3, 0 ], ![ 3, 0, 2, 1 ], ![ 3, 0, 2, 1 ], ![ 3, 2, 0, 1 ] ] : Fin 13 → Fin 4 → Fin 4) c := by
  have ym (s : ℚ) : s ∈ Set.range (fun i : Fin 4 => ![a+b,a,b,0] i) ↔
      (s = a+b ∨ s = a ∨ s = b ∨ s = 0) := by
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  have inj : q 0 ≠ q 1 ∧ q 0 ≠ q 2 ∧ q 0 ≠ q 3 ∧ q 1 ≠ q 2 ∧ q 1 ≠ q 3 ∧ q 2 ≠ q 3 :=
    ⟨qi.ne (by decide),qi.ne (by decide),qi.ne (by decide),qi.ne (by decide),
      qi.ne (by decide),qi.ne (by decide)⟩
  have esc : ¬ ((q 0 = a+b ∨ q 0 = a ∨ q 0 = b ∨ q 0 = 0) ∧
      (q 1 = a+b ∨ q 1 = a ∨ q 1 = b ∨ q 1 = 0) ∧
      (q 2 = a+b ∨ q 2 = a ∨ q 2 = b ∨ q 2 = 0) ∧
      (q 3 = a+b ∨ q 3 = a ∨ q 3 = b ∨ q 3 = 0)) := by
    obtain ⟨i,hi⟩ := out
    intro h
    apply hi
    rw [ym]
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  have rule (u : ℚ) (hu : u = q 0 ∨ u = q 1 ∨ u = q 2 ∨ u = q 3) :
      (u = a+b ∨ u = a ∨ u = b ∨ u = 0) ∨
      ((t-2*u = a+b ∨ t-2*u = a ∨ t-2*u = b ∨ t-2*u = 0) ∧
        t-2*u ≠ q 0 ∧ t-2*u ≠ q 1 ∧ t-2*u ≠ q 2 ∧ t-2*u ≠ q 3) := by
    by_cases e : u ∈ Set.range (fun i : Fin 4 => ![a+b,a,b,0] i)
    · exact Or.inl ((ym _).mp e)
    have hh : ∃ i, q i = u := by
      rcases hu with h|h|h|h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
      · exact ⟨3,h.symm⟩
    obtain ⟨i,rfl⟩ := hh
    obtain ⟨inside,missing⟩ := hit i e
    have n (j) : t - 2*q i ≠ q j := fun h => missing ⟨j,h.symm⟩
    exact Or.inr ⟨(ym _).mp inside,n 0,n 1,n 2,n 3⟩
  have each := four_orders (f 0) (f 1) (f 2) (f 3)
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
  have e0 := law 0
  have e1 := law 1
  have e2 := law 2
  have e3 := law 3
  clear law out hit ym
  rcases each with
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩|
      ⟨j0,j1,j2,j3⟩
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = 0 at e3
    have h0 : q 0 = a + b := by linarith only [e0]
    have h1 : q 1 = a := by linarith only [e1]
    have h2 : q 2 = b := by linarith only [e2]
    have h3 : q 3 = 0 := by linarith only [e3]
    apply False.elim
    apply esc
    rw [h0,h1,h2,h3]
    simp
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = a at e3
    exact (qi.ne (show (1:Fin 4) ≠ 3 by decide) (by linarith only [e1,e3])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = 0 at e3
    exact (qi.ne (show (0:Fin 4) ≠ 1 by decide) (by linarith only [e0,e1])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = a-b at e3
    exact (qi.ne (show (0:Fin 4) ≠ 1 by decide) (by linarith only [e0,e1])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = a at e3
    have h0 : q 0 = a + b := by linarith only [e0]
    have h1 : q 1 = b := by linarith only [e1]
    have h2 : q 2 = 0 := by linarith only [e2]
    have h3 : q 3 = a := by linarith only [e3]
    apply False.elim
    apply esc
    rw [h0,h1,h2,h3]
    simp
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = b at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = a-b at e3
    exact (qi.ne (show (1:Fin 4) ≠ 2 by decide) (by linarith only [e1,e2])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = 0 at e3
    have h0 : q 0 = 2*a - b := by linarith only [e0]
    have h1 : q 1 = 2*b := by linarith only [e1]
    have h2 : q 2 = b := by linarith only [e2]
    have h3 : q 3 = 0 := by linarith only [e3]
    rw [h0,h1,h2,h3] at inj rule esc
    have eqf : (f : Fin 4 → Fin 4) = ![ 1, 0, 2, 3 ] := by
      funext i
      fin_cases i
      · exact j0
      · exact j1
      · exact j2
      · exact j3
    rcases branch1023 a b t nz inj esc rule with h | h
    · exact ⟨0,h,eqf⟩
    · exact ⟨1,h,eqf⟩
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = a at e3
    have h0 : q 0 = 2*a - b := by linarith only [e0]
    have h1 : q 1 = 2*b := by linarith only [e1]
    have h2 : q 2 = b - a := by linarith only [e2]
    have h3 : q 3 = a := by linarith only [e3]
    rw [h0,h1,h2,h3] at inj rule esc
    exact (branch1032 a b t nz inj esc rule).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = 0 at e3
    have h0 : q 0 = 2*a - b := by linarith only [e0]
    have h1 : q 1 = a + b := by linarith only [e1]
    have h2 : q 2 = 2*b - a := by linarith only [e2]
    have h3 : q 3 = 0 := by linarith only [e3]
    rw [h0,h1,h2,h3] at inj rule esc
    exact (branch1203 a b t nz inj esc rule).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = b at e3
    have h0 : q 0 = 2*a - b := by linarith only [e0]
    have h1 : q 1 = a + b := by linarith only [e1]
    have h2 : q 2 = b - a := by linarith only [e2]
    have h3 : q 3 = b := by linarith only [e3]
    rw [h0,h1,h2,h3] at inj rule esc
    have eqf : (f : Fin 4 → Fin 4) = ![ 1, 2, 3, 0 ] := by
      funext i
      fin_cases i
      · exact j0
      · exact j1
      · exact j2
      · exact j3
    rcases branch1230 a b t nz inj esc rule with h | h
    · exact ⟨2,h,eqf⟩
    · exact ⟨3,h,eqf⟩
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = a at e3
    have h0 : q 0 = 2*a - b := by linarith only [e0]
    have h1 : q 1 = b := by linarith only [e1]
    have h2 : q 2 = 2*b - a := by linarith only [e2]
    have h3 : q 3 = a := by linarith only [e3]
    rw [h0,h1,h2,h3] at inj rule esc
    have eqf : (f : Fin 4 → Fin 4) = ![ 1, 3, 0, 2 ] := by
      funext i
      fin_cases i
      · exact j0
      · exact j1
      · exact j2
      · exact j3
    rcases branch1302 a b t nz inj esc rule with h | h
    · exact ⟨4,h,eqf⟩
    · exact ⟨5,h,eqf⟩
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a-b at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = b at e3
    exact (qi.ne (show (1:Fin 4) ≠ 2 by decide) (by linarith only [e1,e2])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = 0 at e3
    exact (qi.ne (show (2:Fin 4) ≠ 3 by decide) (by linarith only [e2,e3])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = a-b at e3
    have h0 : q 0 = 2*a := by linarith only [e0]
    have h1 : q 1 = 2*b := by linarith only [e1]
    have h2 : q 2 = b - a := by linarith only [e2]
    have h3 : q 3 = a - b := by linarith only [e3]
    rw [h0,h1,h2,h3] at inj rule esc
    exact (branch2031 a b t nz inj esc rule).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = 0 at e3
    have h0 : q 0 = 2*a := by linarith only [e0]
    have h1 : q 1 = a := by linarith only [e1]
    have h2 : q 2 = 2*b - a := by linarith only [e2]
    have h3 : q 3 = 0 := by linarith only [e3]
    rw [h0,h1,h2,h3] at inj rule esc
    have eqf : (f : Fin 4 → Fin 4) = ![ 2, 1, 0, 3 ] := by
      funext i
      fin_cases i
      · exact j0
      · exact j1
      · exact j2
      · exact j3
    rcases branch2103 a b t nz inj esc rule with h | h
    · exact ⟨6,h,eqf⟩
    · exact ⟨7,h,eqf⟩
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = 0 at e2
    change 0 + q 3 = b at e3
    have h0 : q 0 = 2*a := by linarith only [e0]
    have h1 : q 1 = a := by linarith only [e1]
    have h2 : q 2 = b - a := by linarith only [e2]
    have h3 : q 3 = b := by linarith only [e3]
    rw [h0,h1,h2,h3] at inj rule esc
    have eqf : (f : Fin 4 → Fin 4) = ![ 2, 1, 3, 0 ] := by
      funext i
      fin_cases i
      · exact j0
      · exact j1
      · exact j2
      · exact j3
    rcases branch2130 a b t nz inj esc rule with h | h
    · exact ⟨8,h,eqf⟩
    · exact ⟨9,h,eqf⟩
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = a-b at e3
    have h0 : q 0 = 2*a := by linarith only [e0]
    have h1 : q 1 = b := by linarith only [e1]
    have h2 : q 2 = 2*b - a := by linarith only [e2]
    have h3 : q 3 = a - b := by linarith only [e3]
    rw [h0,h1,h2,h3] at inj rule esc
    exact (branch2301 a b t nz inj esc rule).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = a at e0
    change -b + q 1 = 0 at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = b at e3
    exact (qi.ne (show (1:Fin 4) ≠ 3 by decide) (by linarith only [e1,e3])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = a at e3
    exact (qi.ne (show (0:Fin 4) ≠ 3 by decide) (by linarith only [e0,e3])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = b at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = a-b at e3
    have h0 : q 0 = a := by linarith only [e0]
    have h1 : q 1 = 2*b := by linarith only [e1]
    have h2 : q 2 = b := by linarith only [e2]
    have h3 : q 3 = a - b := by linarith only [e3]
    rw [h0,h1,h2,h3] at inj rule esc
    have eqf : (f : Fin 4 → Fin 4) = ![ 3, 0, 2, 1 ] := by
      funext i
      fin_cases i
      · exact j0
      · exact j1
      · exact j2
      · exact j3
    rcases branch3021 a b t nz inj esc rule with h | h
    · exact ⟨10,h,eqf⟩
    · exact ⟨11,h,eqf⟩
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = a at e3
    exact (qi.ne (show (0:Fin 4) ≠ 1 by decide) (by linarith only [e0,e1])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = a-b at e1
    change (a-b) + q 2 = a at e2
    change 0 + q 3 = b at e3
    exact (qi.ne (show (0:Fin 4) ≠ 1 by decide) (by linarith only [e0,e1])).elim
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = b at e2
    change 0 + q 3 = a-b at e3
    have h0 : q 0 = a := by linarith only [e0]
    have h1 : q 1 = a + b := by linarith only [e1]
    have h2 : q 2 = 2*b - a := by linarith only [e2]
    have h3 : q 3 = a - b := by linarith only [e3]
    rw [h0,h1,h2,h3] at inj rule esc
    have eqf : (f : Fin 4 → Fin 4) = ![ 3, 2, 0, 1 ] := by
      funext i
      fin_cases i
      · exact j0
      · exact j1
      · exact j2
      · exact j3
    exact ⟨12,branch3201 a b t nz inj esc rule,eqf⟩
  · rw [j0] at e0; rw [j1] at e1; rw [j2] at e2; rw [j3] at e3
    change -a + q 0 = 0 at e0
    change -b + q 1 = a at e1
    change (a-b) + q 2 = a-b at e2
    change 0 + q 3 = b at e3
    have h0 : q 0 = a := by linarith only [e0]
    have h1 : q 1 = a + b := by linarith only [e1]
    have h2 : q 2 = 0 := by linarith only [e2]
    have h3 : q 3 = b := by linarith only [e3]
    apply False.elim
    apply esc
    rw [h0,h1,h2,h3]
    simp

set_option maxHeartbeats 800000 in
lemma reflected_rigid :
    ∀ a b t : ℚ,
    let x : Fin 4 → ℚ := ![-a,-b,a-b,0]
    let y : Fin 4 → ℚ := ![a+b,a,b,0]
    let z : Fin 4 → ℚ := ![b,a-b,a,0]
    let viable : (Fin 4 → ℚ) → Prop := fun q =>
      Injective q ∧ (∃ i, q i ∉ Set.range y) ∧
      (∃ f : Equiv.Perm (Fin 4), ∀ i, x i + q i = z (f i)) ∧
      (∀ i, q i ∉ Set.range y → t - 2 * q i ∈ Set.range y ∧ t - 2 * q i ∉ Set.range q)
    Injective x → Injective y → ∀ q q', viable q → viable q' → q = q' := by
  intro a b t x y z viable hx hy q g hq hg
  obtain ⟨iq,oq,⟨f,fq⟩,wq⟩ := hq
  obtain ⟨ig,og,⟨k,kg⟩,wg⟩ := hg
  have nz : -a ≠ -b ∧ -a ≠ a-b ∧ -a ≠ 0 ∧ -b ≠ a-b ∧ -b ≠ 0 ∧ a-b ≠ 0 ∧ a+b ≠ 0 :=
    ⟨hx.ne (show (0:Fin 4) ≠ 1 by decide),hx.ne (show (0:Fin 4) ≠ 2 by decide),
     hx.ne (show (0:Fin 4) ≠ 3 by decide),hx.ne (show (1:Fin 4) ≠ 2 by decide),
     hx.ne (show (1:Fin 4) ≠ 3 by decide),hx.ne (show (2:Fin 4) ≠ 3 by decide),
     hy.ne (show (0:Fin 4) ≠ 3 by decide)⟩
  obtain ⟨i,ri,fi⟩ := readout a b t q f nz iq oq fq wq
  obtain ⟨j,rj,kj⟩ := readout a b t g k nz ig og kg wg
  let D : Fin 13 → ℚ := ![ 4, 4, 7, 5, 7, 5, 7, 5, 7, 5, 1, 1, 2 ]
  let N : Fin 13 → ℚ := ![ 21, 27, 6, 6, 18, 18, 27, 21, 12, 12, 12, 4, 3 ]
  have test : ∀ i j : Fin 13, (![ 4, 4, 7, 5, 7, 5, 7, 5, 7, 5, 1, 1, 2 ] : Fin 13 → ℕ) i * (![ 21, 27, 6, 6, 18, 18, 27, 21, 12, 12, 12, 4, 3 ] : Fin 13 → ℕ) j =
      (![ 4, 4, 7, 5, 7, 5, 7, 5, 7, 5, 1, 1, 2 ] : Fin 13 → ℕ) j * (![ 21, 27, 6, 6, 18, 18, 27, 21, 12, 12, 12, 4, 3 ] : Fin 13 → ℕ) i → i = j := by decide
  have bn : b ≠ 0 := by
    intro e
    exact nz.2.2.2.2.1 (by rw [e, neg_zero])
  have uniq : i = j := by
    apply test
    have cr : D i * N j = D j * N i := by
      apply mul_right_cancel₀ bn
      rw [mul_assoc,← rj,mul_assoc,← ri]
      ring
    have lift (h : Fin 13) : ((![ 4, 4, 7, 5, 7, 5, 7, 5, 7, 5, 1, 1, 2 ] : Fin 13 → ℕ) h : ℚ) = D h ∧
        ((![ 21, 27, 6, 6, 18, 18, 27, 21, 12, 12, 12, 4, 3 ] : Fin 13 → ℕ) h : ℚ) = N h := by
      fin_cases h <;> norm_num [D,N]
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_mul,Nat.cast_mul,(lift i).1,(lift j).2,(lift j).1,(lift i).2]
    exact cr
  rw [uniq] at fi
  have ef : f = k := Equiv.ext (congrFun (fi.trans kj.symm))
  rw [ef] at fq
  exact funext (fun i => add_left_cancel ((fq i).trans (kg i).symm))

/-!
## Joining the triple and its four-point complement

Use the complementary four-set to compare three matchings which do not cross
the cut. They force a two-parameter parallelogram. A crossing then determines
the sum of the three Y-labels up to a scale specific to its permutation.
-/

lemma perm_set {A : Finset (Fin 7)} (p : Equiv.Perm (Fin 7))
    (hp : ∀ i ∈ A, p i ∈ A) :
    ∀ i, p i ∈ A ↔ i ∈ A := by
  have he : A.image p = A :=
    eq_of_subset_of_card_le (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact hp i hi) (card_image_of_injective A p.injective).ge
  refine fun i => ⟨fun hi => ?_, hp i⟩
  have : p i ∈ A.image p := by rw [he]; exact hi
  obtain ⟨j,hj,h⟩ := mem_image.mp this
  exact p.injective h ▸ hj

lemma triple {X Y : Fin 7 → ℚ} (P S : Equiv.Perm (Fin 7)) (T : Finset (Fin 7))
    (hx : Injective X) (hy : Injective Y) (hT : T.card = 3)
    (hp : ∀ i, P i ∈ T ↔ i ∈ T)
    (hs : ∀ i, S i ∈ T ↔ i ∈ T)
    (law : ∀ i, X i + Y (P i) = X (S i) + Y (S i))
    (mv : ∃ i ∈ T, P i ≠ i) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧
      P a = b ∧ P b = c ∧ P c = a ∧
      X a + Y b = X c + Y c ∧ X b + Y c = X a + Y a ∧ X c + Y a = X b + Y b := by
  obtain ⟨a,ha,ma⟩ := mv
  let b := P a
  let c := S a
  have hb : b ∈ T := (hp a).mpr ha
  have hc : c ∈ T := (hs a).mpr ha
  have move i (m : P i ≠ i) : i ≠ S i ∧ P i ≠ S i := by
    have e := law i
    constructor
    · intro g
      rw [← g] at e
      exact m (hy (add_left_cancel e))
    · intro g
      rw [← g] at e
      exact m (hx (add_right_cancel e.symm))
  obtain ⟨ac,bc⟩ := move a ma
  have ab : a ≠ b := Ne.symm ma
  have e : T = {a,b,c} := by
    symm
    have hm : ({a,b,c} : Finset (Fin 7)).card = 3 := card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
    refine eq_of_subset_of_card_le ?_ (by rw [hT,hm])
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have mB : P b ≠ b := P.injective.ne ab.symm
  obtain ⟨db,eb⟩ := move b mB
  have d1 : S b ≠ c := S.injective.ne ab.symm
  have sb : S b = a := by
    have hs' := (hs b).mpr hb
    simp only [e,mem_insert,mem_singleton] at hs'
    exact hs'.resolve_right (not_or.mpr ⟨db.symm,d1⟩)
  have pb : P b = c := by
    have hp' := (hp b).mpr hb
    rw [sb] at eb
    simp only [e,mem_insert,mem_singleton] at hp'
    exact (hp'.resolve_left eb).resolve_left mB
  have pc : P c = a := by
    have hp' := (hp c).mpr hc
    simp only [e,mem_insert,mem_singleton] at hp'
    exact hp'.resolve_right (not_or.mpr ⟨P.injective.ne ac.symm,
      fun g => bc (P.injective (pb.trans g.symm))⟩)
  have sc : S c = b := by
    have hs' := (hs c).mpr hc
    simp only [e,mem_insert,mem_singleton] at hs'
    exact (hs'.resolve_left (by rw [← sb]; exact S.injective.ne bc.symm)).resolve_right
      (S.injective.ne ac.symm)
  refine ⟨a,b,c,ab,ac,bc,e,rfl,pb,pc,law a,?_,?_⟩
  · simpa only [pb,sb] using law b
  · simpa only [pc,sc] using law c

lemma agree_three {X Y : Fin 7 → ℚ} {T : Finset (Fin 7)} (hT : T.card = 3)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (hx : Injective X) (hy : Injective Y) (hs : ∀ h i, S h i ∈ T ↔ i ∈ T)
    (law : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) :
    ∃ u : Fin 6 → Bool, ∀ h k, (∀ i, P h i ∈ T ↔ i ∈ T) →
      (∀ i, P k i ∈ T ↔ i ∈ T) → u h = u k → ∀ i ∈ T, P h i = P k i := by
  classical
  refine ⟨fun h => decide (∀ i ∈ T, P h i = i), ?_⟩
  intro h k ph pk hu
  by_cases same : ∀ i ∈ T, P h i = i
  · have sk : ∀ i ∈ T, P k i = i := (show (∀ i ∈ T, P h i = i) ↔ ∀ i ∈ T, P k i = i by simpa using hu).mp same
    exact fun i hi => (same i hi).trans (sk i hi).symm
  have sk : ¬∀ i ∈ T, P k i = i := by simpa [same] using hu
  push Not at same sk
  obtain ⟨a,b,c,ab,ac,bc,e,h1,h2,h3,ha,hb,hc⟩ :=
    triple (P h) (S h) T hx hy hT ph (hs h) (law h) same
  obtain ⟨d,f,g,df,dg,fg,eg,k1,k2,k3,ka,kb,kc⟩ :=
    triple (P k) (S k) T hx hy hT pk (hs k) (law k) sk
  let shift := fun (p : Equiv.Perm (Fin 7)) i => X (p i) - Y i
  have hh : ∀ i ∈ T, shift (P h) i = X b - Y a := by
    intro i hi
    simp only [e,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp only [shift,h1,h2,h3] <;> linarith only [ha,hb,hc]
  have hk : ∀ i ∈ T, shift (P k) i = X f - Y d := by
    intro i hi
    simp only [eg,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp only [shift,k1,k2,k3] <;> linarith only [ka,kb,kc]
  have st : X b - Y a = X f - Y d := by
    have eX : X a + X b + X c = X d + X f + X g := by
      have he : ∑ i ∈ T, X i = ∑ i ∈ T, X i := rfl
      conv_lhs at he => rw [e]
      conv_rhs at he => rw [eg]
      simp [ab,ac,bc,df,dg,fg] at he
      linarith only [he]
    have eY : Y a + Y b + Y c = Y d + Y f + Y g := by
      have he : ∑ i ∈ T, Y i = ∑ i ∈ T, Y i := rfl
      conv_lhs at he => rw [e]
      conv_rhs at he => rw [eg]
      simp [ab,ac,bc,df,dg,fg] at he
      linarith only [he]
    linarith only [ha,hb,hc,ka,kb,kc,eX,eY]
  intro i hi
  exact hx (sub_left_inj.mp ((hh i hi).trans (st.trans (hk i hi).symm)))

lemma spill {X Y : Fin 7 → ℚ} {T : Finset (Fin 7)} (hT : T.card = 3)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (hx : Injective X) (hy : Injective Y) (hs : ∀ h i, S h i ∈ T ↔ i ∈ T)
    (law : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (h : Fin 6) (ph : ∀ i, P h i ∈ T ↔ i ∈ T) (mh : ∃ i ∈ T, P h i ≠ i) :
    ∃ t : ℚ, (∀ i ∈ T, ∀ j ∈ T, t - 2 * Y i = Y j → i = j) ∧ ∀ k, ¬ (∀ i ∈ T, P k i ∈ T) →
      ∀ i ∈ T, Y (P k (P h i)) = t - 2 * Y i := by
  obtain ⟨a,b,c,ab,ac,bc,e,h1,h2,h3,ha,hb,hc⟩ :=
    triple (P h) (S h) T hx hy hT ph (hs h) (law h) mh
  refine ⟨Y a + Y b + Y c, ?_, ?_⟩
  · intro i hi j hj he
    have ab' := hy.ne ab
    have ac' := hy.ne ac
    have bc' := hy.ne bc
    simp only [e,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | rfl | exfalso; apply ab'; linarith only [he]
            | exfalso; apply ac'; linarith only [he]
            | exfalso; apply bc'; linarith only [he]
  intro k cross
  have hit (i : Fin 7) (hi : i ∈ T) : S k i = a ∨ S k i = b ∨ S k i = c := by
    simpa only [e,mem_insert,mem_singleton] using (hs k i).mpr hi
  have sa := hit a (by simp [e])
  have sb := hit b (by simp [e])
  have sc := hit c (by simp [e])
  have dab := (S k).injective.ne ab
  have dac := (S k).injective.ne ac
  have dbc := (S k).injective.ne bc
  have perms : (S k a = a ∧ S k b = b ∧ S k c = c) ∨
      (S k a = a ∧ S k b = c ∧ S k c = b) ∨
      (S k a = b ∧ S k b = a ∧ S k c = c) ∨
      (S k a = b ∧ S k b = c ∧ S k c = a) ∨
      (S k a = c ∧ S k b = a ∧ S k c = b) ∨
      (S k a = c ∧ S k b = b ∧ S k c = a) := by
    grind -lia -ring -linarith only
  have u := law k a
  have v := law k b
  have w := law k c
  have bad (h₁ : P k a ∈ T) (h₂ : P k b ∈ T) (h₃ : P k c ∈ T) : False := by
    apply cross
    intro i hi
    simp only [e,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  rcases perms with ⟨g,j,l⟩|⟨g,j,l⟩|⟨g,j,l⟩|⟨g,j,l⟩|⟨g,j,l⟩|⟨g,j,l⟩ <;>
    rw [g] at u <;> rw [j] at v <;> rw [l] at w
  · exact (bad (by rw [hy (add_left_cancel u),e]; simp)
       (by rw [hy (add_left_cancel v),e]; simp)
       (by rw [hy (add_left_cancel w),e]; simp)).elim
  · exact ((P k).injective.ne ac (hy (by linarith only [u,w,hb,ha,hc]))).elim
  · exact ((P k).injective.ne bc (hy (by linarith only [v,w,hb,ha,hc]))).elim
  · intro i hi
    simp only [e,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp only [h1,h2,h3] <;> linarith only [u,v,w,ha,hb,hc]
  · exact (bad (by rw [hy (add_left_cancel (u.trans ha.symm)),e]; simp)
       (by rw [hy (add_left_cancel (v.trans hb.symm)),e]; simp)
       (by rw [hy (add_left_cancel (w.trans hc.symm)),e]; simp)).elim
  · exact ((P k).injective.ne ab (hy (by linarith only [u,v,hb,ha,hc]))).elim

lemma image_inside {T : Finset (Fin 7)} (f : Fin 4 → Fin 7)
    (hf : ∀ i, f i ∈ Tᶜ) (cover : ∀ j ∈ Tᶜ, ∃ i, f i = j)
    (Y : Fin 7 → ℚ) (v : ℚ) (y : Fin 4 → ℚ)
    (h : Set.range (Y ∘ f) = Set.range (fun i => v + y i))
    (hy : Injective Y) (j : Fin 7) :
    Y j - v ∈ Set.range y ↔ j ∈ Tᶜ := by
  constructor
  · rintro ⟨i,he⟩
    have hm : Y j ∈ Set.range (Y ∘ f) := by
      rw [h]
      exact ⟨i, by dsimp; linarith⟩
    obtain ⟨k,hk⟩ := hm
    have ee : f k = j := hy hk
    exact ee ▸ hf k
  · intro hj
    obtain ⟨k,rfl⟩ := cover _ hj
    have hm : Y (f k) ∈ Set.range (Y ∘ f) := ⟨k,rfl⟩
    rw [h] at hm
    obtain ⟨i,he⟩ := hm
    exact ⟨i,by dsimp at he; linarith⟩

lemma restrict_perm {T : Finset (Fin 7)} (u : Fin 4 ≃ ↥T)
    (p : Equiv.Perm (Fin 7)) (hp : ∀ i, p i ∈ T ↔ i ∈ T) :
    ∃ q : Equiv.Perm (Fin 4), ∀ i, p (u i) = (u (q i)).val := by
  let f : Fin 4 → Fin 4 := fun i => u.symm ⟨p (u i), (hp _).mpr (u i).property⟩
  have e i : p (u i) = (u (f i)).val := by simp [f]
  have fi : Injective f := by
    intro i j h
    exact u.injective (Subtype.ext (p.injective ((e i).trans (by rw [h,← e j]))))
  exact ⟨Equiv.ofBijective f (⟨fi,Finite.surjective_of_injective fi⟩),e⟩

lemma classify_four {T : Finset (Fin 7)} (ht : T.card = 3)
    (X Y : Fin 7 → ℚ) (P S : Fin 6 → Equiv.Perm (Fin 7))
    (hx : Injective X) (hy : Injective Y) (hs : ∀ h i, S h i ∈ T ↔ i ∈ T)
    (law : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (K : Finset (Fin 6)) (hk : K.card = 4)
    (stable : ∀ h ∈ K, ∀ i, P h i ∈ T ↔ i ∈ T)
    (trade : ∀ F G : Finset (Fin 6), F.card = G.card →
      (∀ i j, (F.filter fun h => P h i = j).card = (G.filter fun h => P h i = j).card) → F = G) :
    (∃ h ∈ K, ∃ i ∈ T, P h i ≠ i) ∧
    ∃ (u : Fin 4 ≃ ↥(Tᶜ)) (e d : Equiv.Perm (Fin 4)) (a b r v : ℚ),
      (∀ i, X (u (e i)) = r + ![-a,-b,a-b,0] i) ∧
      Set.range (fun i => Y (u i)) = Set.range (fun i : Fin 4 => v + ![a+b,a,b,0] i) ∧
      (∀ i, X (u (d i)) + Y (u (d i)) = r + v + ![b,a-b,a,0] i) := by
  have ht' : Tᶜ.card = 4 := by rw [card_compl,ht]; rfl
  let u := (equivFinOfCardEq ht').symm
  have perm h : ∃ q : Equiv.Perm (Fin 4),
      h ∈ K → ∀ i, P h (u i) = (u (q i)).val := by
    by_cases hm : h ∈ K
    · obtain ⟨q,hq⟩ := restrict_perm u (P h) (fun i => by simp [stable h hm i])
      exact ⟨q,fun _ => hq⟩
    · exact ⟨1,fun h => (hm h).elim⟩
  choose p pe using perm
  choose s se using fun h => restrict_perm u (S h) (fun i => by simp [hs h i])
  obtain ⟨w,agree⟩ := agree_three ht P S hx hy hs law
  have same (h k) (hp : p h = p k) (i : Fin 7) (hi : i ∉ T)
      (hh : h ∈ K) (hk' : k ∈ K) : P h i = P k i := by
    obtain ⟨j,hj⟩ := u.surjective ⟨i,mem_compl.mpr hi⟩
    have he : (u j).val = i := congrArg Subtype.val hj
    rw [← he,pe h hh,pe k hk',hp]
  have eq (h k) (hh : h ∈ K) (hk' : k ∈ K) (ep : p h = p k) (ew : w h = w k) : h = k := by
    have e : P h = P k := by
      apply Equiv.ext; intro i
      by_cases hi : i ∈ T
      · exact agree h k (stable h hh) (stable k hk') ew i hi
      · exact same h k ep i hi hh hk'
    have he := trade {h} {k} (by simp) (fun i j => by
      simp only [filter_singleton,e]; split <;> simp)
    simpa using he
  have rect (a b c d : Fin 6) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
      (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
      (pa : p a = p b) (pc : p c = p d) : False := by
    have wab : w a ≠ w b := fun ww => ab (eq a b ha hb pa ww)
    have wcd : w c ≠ w d := fun ww => cd (eq c d hc hd pc ww)
    have collision (u' v' : Fin 6) (hu : u' ∈ K) (hv : v' ∈ K)
        (au : a ≠ u') (wb : w b = w v') (wa : w a = w u')
        (pv : p u' = p v') : False := by
      have cnt (i j) : (({a,v'} : Finset (Fin 6)).filter fun h => P h i = j).card =
          (({b,u'} : Finset (Fin 6)).filter fun h => P h i = j).card := by
        have e : (P a i = P b i ∧ P v' i = P u' i) ∨
            (P a i = P u' i ∧ P v' i = P b i) := by
          by_cases hi : i ∈ T
          · exact Or.inr ⟨agree a u' (stable a ha) (stable u' hu) wa i hi,
              agree v' b (stable v' hv) (stable b hb) wb.symm i hi⟩
          · exact Or.inl ⟨same a b pa i hi ha hb, same v' u' pv.symm i hi hv hu⟩
        have nc : a ≠ v' := fun g => wab (by rw [g,wb])
        have nd : b ≠ u' := fun g => wab (by rw [g,wa])
        rcases e with ⟨r,s'⟩ | ⟨r,s'⟩
        · simp only [filter_insert,filter_singleton,r,s']
          split_ifs <;> simp [nc,nd]
        · simp only [filter_insert,filter_singleton,r,s']
          split_ifs <;> simp [nc,nd]
      have nc : a ≠ v' := fun g => wab (by rw [g,wb])
      have nd : b ≠ u' := fun g => wab (by rw [g,wa])
      have he := trade {a,v'} {b,u'} (by simp [nc,nd]) cnt
      have hh : a ∈ ({b,u'} : Finset (Fin 6)) := by rw [← he]; simp
      simp only [mem_insert,mem_singleton] at hh
      have hu' := hh.resolve_left ab
      exact au hu'
    have colors (a' b' c' d' : Bool) (h : a' ≠ b') (g : c' ≠ d') :
        (b' = d' ∧ a' = c') ∨ (b' = c' ∧ a' = d') := by
      cases a' <;> cases b' <;> cases c' <;> cases d' <;> first | contradiction | decide
    rcases colors _ _ _ _ wab wcd with ⟨u',v'⟩ | ⟨u',v'⟩
    · exact collision c d hc hd ac u' v' pc
    · exact collision d c hd hc ad u' v' pc.symm
  have pick : ∃ a b c, a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ p a ≠ p b ∧ p a ≠ p c ∧ p b ≠ p c := by
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,ed⟩ := card_eq_four.mp hk
    have ha : a ∈ K := by simp [ed]
    have hb : b ∈ K := by simp [ed]
    have hc : c ∈ K := by simp [ed]
    have hd : d ∈ K := by simp [ed]
    have nr := rect a b c d ha hb hc hd ab ac ad bc bd cd
    have ns := rect a c b d ha hc hb hd ac ab ad bc.symm cd bd
    have nt := rect a d b c ha hd hb hc ad ab ac bd.symm cd.symm bc
    have ea := eq a b ha hb
    have eb := eq a c ha hc
    have ec := eq a d ha hd
    have ed' := eq b c hb hc
    have ee := eq b d hb hd
    have ef := eq c d hc hd
    have aux (i j k : Bool) : i = j ∨ i = k ∨ j = k := by
      cases i <;> cases j <;> cases k <;> decide
    suffices (p a ≠ p b ∧ p a ≠ p c ∧ p b ≠ p c) ∨
        (p a ≠ p b ∧ p a ≠ p d ∧ p b ≠ p d) ∨
        (p a ≠ p c ∧ p a ≠ p d ∧ p c ≠ p d) ∨
        (p b ≠ p c ∧ p b ≠ p d ∧ p c ≠ p d) by
      rcases this with h|h|h|h
      · exact ⟨a,b,c,ha,hb,hc,h⟩
      · exact ⟨a,b,d,ha,hb,hd,h⟩
      · exact ⟨a,c,d,ha,hc,hd,h⟩
      · exact ⟨b,c,d,hb,hc,hd,h⟩
    have b1 := aux (w a) (w b) (w c)
    have b2 := aux (w a) (w b) (w d)
    have b3 := aux (w a) (w c) (w d)
    have b4 := aux (w b) (w c) (w d)
    grind -ring -lia -linarith only
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := pick
  let j : Fin 3 → Fin 6 := ![a,b,c]
  have pm : ∀ i, j i ∈ K := by intro i; fin_cases i <;> assumption
  have ij : Injective (fun i => p (j i)) := by
    intro i l e
    fin_cases i <;> fin_cases l <;> simp [j,ab,ac,bc,ab.symm,ac.symm,bc.symm] at e ⊢
  have ii : Injective (fun i => (u i).val) := fun i l e => u.injective (Subtype.ext e)
  obtain ⟨cap,g,d,a',b',r,v,hx',hy',hz'⟩ := affine_complete (fun i => X (u i)) (fun i => Y (u i))
    (fun i => X (u i) + Y (u i)) (fun i => p (j i)) (fun i => s (j i))
    (hx.comp ii) (hy.comp ii) (fun h i => by
      simpa only [pe _ (pm h) i,se (j h) i] using law (j h) (u i))
    (fun _ _ eq' => ij (Equiv.ext eq'))
  refine ⟨?_,u,g,d,a',b',r,v,hx',hy',hz'⟩
  by_contra! bad
  have ih : Set.InjOn p ↑K := by
    intro h hh k hk' ep
    have ee : P h = P k := by
      apply Equiv.ext
      intro i
      by_cases hi : i ∈ T
      · exact (bad h hh i hi).trans (bad k hk' i hi).symm
      · exact same h k ep i hi hh hk'
    have he := trade {h} {k} (by simp) (fun i j => by
      simp only [filter_singleton,ee]; split <;> simp)
    simpa using he
  have sub : K.image p ⊆ univ.image (fun i => p (j i)) := by
    intro m hm
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hm
    obtain ⟨i,hi⟩ := cap (p h) (s h) (fun l => by
      simpa only [pe h hh l,se h l] using law h (u l))
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  have ct := card_le_card sub
  rw [card_image_iff.mpr ih,hk,card_image_of_injective _ ij] at ct
  exact (by decide : ¬4 ≤ (univ : Finset (Fin 3)).card) ct

end TripleCut

open TripleCut

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨X,Y,P,S,T,ht,_,_,_,hx,hy,law,hs,hc,trade⟩
  let K := univ.filter fun h => ∀ i ∈ T, P h i ∈ T
  have stable (h) (hh : h ∈ K) := perm_set (P h) (mem_filter.mp hh).2
  have unst (h) (hh : h ∉ K) : ¬∀ i ∈ T, P h i ∈ T :=
    fun h' => hh (mem_filter.mpr ⟨mem_univ _,h'⟩)
  obtain ⟨⟨h,hh,mh⟩,u,e,d,a,b,r,v,hX,hY,hZ⟩ := classify_four ht X Y P S hx hy hs law K hc stable trade
  let x : Fin 4 → ℚ := ![-a,-b,a-b,0]
  let y : Fin 4 → ℚ := ![a+b,a,b,0]
  let z : Fin 4 → ℚ := ![b,a-b,a,0]
  have xin : Injective x := by
    intro i j h
    exact e.injective (u.injective (Subtype.ext (hx ((hX i).trans (by change r + x i = X (u (e j)); rw [hX j]; exact congrArg (r + ·) h)))))
  have yin : Injective y := by
    have hr : (Set.range (fun i => Y (u i))).ncard = 4 := by
      have yi : Injective (fun i => Y (u i)) := fun _ _ eq => u.injective (Subtype.ext (hy eq))
      simpa using Set.ncard_range_of_injective yi
    rw [hY] at hr
    have vi : Injective (fun i => v + y i) := by
      have he : (Set.range (fun i => v + y i)) = ↑(univ.image (fun i => v + y i)) := by
        ext z'
        simp
      change (Set.range (fun i => v + y i)).ncard = 4 at hr
      rw [he,Set.ncard_coe_finset] at hr
      have h := card_image_iff.mp (show (univ.image (fun i => v + y i)).card = univ.card
          by rw [hr]; rfl)
      exact fun i j hg => h (mem_univ i) (mem_univ j) hg
    exact fun _ _ e' => vi (congrArg (v + ·) e')
  have cover : ∀ j ∈ Tᶜ, ∃ i, (u i).val = j := by
    intro j hj
    obtain ⟨i,h⟩ := u.surjective ⟨j,hj⟩
    exact ⟨i,congrArg Subtype.val h⟩
  have inside := image_inside (fun i => (u i).val) (fun i => (u i).property) cover Y v y hY hy
  obtain ⟨t,fixT,reflect⟩ := spill ht P S hx hy hs law h (stable h hh) mh
  have co (k) : ∀ i, S k i ∈ Tᶜ ↔ i ∈ Tᶜ := fun i => by simp [hs k i]
  let q := fun k (i : Fin 4) => Y (P k (u (e i))) - v
  have check (k) (out : k ∉ K) : Injective (q k) ∧ (∃ i, q k i ∉ Set.range y) ∧
      (∃ f : Equiv.Perm (Fin 4), ∀ i, x i + q k i = z (f i)) ∧
      (∀ i, q k i ∉ Set.range y → t - 3*v - 2 * q k i ∈ Set.range y ∧
          t - 3*v - 2*q k i ∉ Set.range (q k)) := by
    refine ⟨?_,?_,?_,?_⟩
    · exact fun _ _ g => e.injective (u.injective (Subtype.ext
        ((P k).injective (hy (sub_left_inj.mp g)))))
    · by_contra! allin
      have stay : ∀ i ∈ Tᶜ, P k i ∈ Tᶜ := by
        intro i hi
        obtain ⟨j,hj⟩ := cover i hi
        rw [← hj,← e.apply_symm_apply j]
        exact (inside _).mp (allin (e.symm j))
      exact unst k out (fun i hi => by
        by_contra g
        exact (mem_compl.mp ((perm_set _ stay i).mp (mem_compl.mpr g))) hi)
    · obtain ⟨s,se⟩ := restrict_perm u (S k) (co k)
      let f := (e.trans s).trans d.symm
      refine ⟨f,fun i => ?_⟩
      have hl := law k (u (e i))
      rw [se] at hl
      have he' : d (f i) = s (e i) := by simp [f]
      rw [← he'] at hl
      change X (u (e i)) + Y (P k (u (e i))) = X (u (d (f i))) + Y (u (d (f i))) at hl
      have h1 : X (u (e i)) = r + x i := hX i
      have h2 : X (u (d (f i))) + Y (u (d (f i))) = r + v + z (f i) := hZ _
      dsimp only [q]
      linarith only [hl,h1,h2]
    · intro i ho
      have it : P k (u (e i)) ∈ T := by
        by_contra g
        exact ho ((inside _).mpr (mem_compl.mpr g))
      let j := P h (P k (u (e i)))
      have hj : j ∈ T := (stable h hh _).mpr it
      have hout : Y (P k j) = t - 2 * Y (P k (u (e i))) := reflect k (unst k out) _ it
      have er : t - 3*v - 2 * q k i = Y (P k j) - v := by
        dsimp only [q]
        linarith only [hout]
      rw [er]
      constructor
      · apply (inside _).mpr
        rw [mem_compl]
        intro hj'
        have eg := fixT _ it _ hj' hout.symm
        have hj'2 : (u (e i)).val = j := (P k).injective eg
        exact mem_compl.mp (u (e i)).property (hj'2.symm ▸ hj)
      · rintro ⟨l,hl⟩
        have eg : (u (e l)).val = j := (P k).injective (hy (sub_left_inj.mp hl))
        exact mem_compl.mp (u (e l)).property (eg.symm ▸ hj)
  have cc : Kᶜ.card = 2 := by rw [card_compl,hc]; rfl
  obtain ⟨k,l,kl,ek⟩ := card_eq_two.mp cc
  have ok : k ∉ K := mem_compl.mp (by rw [ek]; simp)
  have ol : l ∉ K := mem_compl.mp (by rw [ek]; simp)
  have eq := reflected_rigid a b (t - 3*v) xin yin (q k) (q l) (check k ok) (check l ol)
  have eqU : ∀ i ∈ Tᶜ, P k i = P l i := by
    intro i hi
    obtain ⟨j,hj⟩ := cover i hi
    have eq' := congrFun eq (e.symm j)
    simp only [q,e.apply_symm_apply,hj] at eq'
    exact hy (sub_left_inj.mp eq')
  have eqT : ∀ i ∈ T, P k i = P l i := by
    intro i hi
    let j := (P h).symm i
    have ji : P h j = i := (P h).apply_symm_apply i
    have hj : j ∈ T := (stable h hh _).mp (ji.symm ▸ hi)
    rw [← ji]
    exact hy ((reflect k (unst k ok) j hj).trans (reflect l (unst l ol) j hj).symm)
  have ep : P k = P l := by
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ T
    · exact eqT i hi
    · exact eqU i (mem_compl.mpr hi)
  have ee := trade {k} {l} (by simp) (fun i j => by
    simp only [filter_singleton,ep]; split <;> simp)
  exact kl (by simpa using ee)


