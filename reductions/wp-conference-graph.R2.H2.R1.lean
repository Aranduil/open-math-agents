import OMAReductions.R_wp_conference_graph_R2

-- Credit: @qixingyiguan
-- An extremal criterion with no regularity assumption.

namespace OMA.R_wp_conference_graph_R2_H2_R1

open SimpleGraph Finset
open scoped Classical

/-- Square orders: a packing with enough edges. -/
def H1 : Prop :=
  ∀ v : ℕ, 1 < v → v % 4 = 1 → (∃ a b : ℕ, v = a ^ 2 + b ^ 2) →
    ¬ IsPrimePow v → ¬ Squarefree v → IsSquare v →
    ∃ G : SimpleGraph (Fin v), v * ((v-1)/2) ≤ ∑ x, G.degree x ∧
      ∀ x y, x ≠ y → Fintype.card (G.commonNeighbors x y) +
        (if G.Adj x y then 1 else 0) ≤ (v-1)/4

/-- Nonsquare orders with repeated factors: the same one-sided packing problem. -/
def H2 : Prop :=
  ∀ v : ℕ, 1 < v → v % 4 = 1 → (∃ a b : ℕ, v = a ^ 2 + b ^ 2) →
    ¬ IsPrimePow v → ¬ Squarefree v → ¬ IsSquare v →
    ∃ G : SimpleGraph (Fin v), v * ((v-1)/2) ≤ ∑ x, G.degree x ∧
      ∀ x y, x ≠ y → Fintype.card (G.commonNeighbors x y) +
        (if G.Adj x y then 1 else 0) ≤ (v-1)/4

theorem main : H1 → H2 → OMA.R_wp_conference_graph_R2.H2 := by
  intro sqCase other v hv mod4 squares np ns
  obtain ⟨G,dense,cap⟩ := (em (IsSquare v)).elim
    (sqCase v hv mod4 squares np ns) (other v hv mod4 squares np ns)
  let m : ℤ := ↑((v-1)/4)
  have vm : (v : ℤ) = 4*m+1 := by unfold m; omega
  let A := fun x y => if G.Adj x y then (1:ℤ) else 0
  let D := fun x => (G.degree x : ℤ)
  let N := fun x y => (Fintype.card (G.commonNeighbors x y) : ℤ)
  have row (x) : ∑ z, A x z = D x := by
    simp only [A,D,sum_boole,← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  have col (x) : ∑ z, A z x = D x := by
    rw [← row x]
    exact sum_congr rfl fun z _ => by simp only [A,G.adj_comm z x]
  have dot (x y) : N x y = ∑ z, A x z * A y z := by
    let P := fun z => G.Adj x z ∧ G.Adj y z
    have eq : (G.commonNeighbors x y).toFinset = univ.filter P := by
      ext z
      simp [P,mem_commonNeighbors]
    unfold N
    rw [← Set.toFinset_card,eq,← sum_boole]
    apply sum_congr rfl
    intro z _
    by_cases hx : G.Adj x z <;> simp [P,A,hx]
  let L := fun x y => N x y + A x y
  let U := fun x y => m + if y = x then D x - m else 0
  have bound (x y) : L x y ≤ U x y := by
    by_cases h : y = x
    · subst y
      have diag : N x x = D x := by
        rw [dot,← row x]
        exact sum_congr rfl fun z _ => by by_cases e : G.Adj x z <;> simp [A,e]
      simp [L,U,diag,A]
    · have t := cap x y (Ne.symm h)
      simp only [L,U,h,if_false,add_zero,N,A,m]
      by_cases a : G.Adj x y <;> simp only [a,if_true,if_false] at t ⊢ <;> exact_mod_cast t
  have walks : ∑ x, ∑ y, N x y = ∑ z, D z ^ 2 := by
    calc
      _ = ∑ x, ∑ z, A x z * D z := by
        apply sum_congr rfl
        intro x _
        simp_rw [dot]
        rw [sum_comm]
        simp_rw [← mul_sum,col]
      _ = _ := by
        rw [sum_comm]
        simp_rw [← sum_mul,col,pow_two]
  have leftSum : ∑ x, ∑ y, L x y = (∑ z, D z ^ 2) + ∑ x, D x := by
    simp only [L,sum_add_distrib,row,walks]
  have rightSum : ∑ x, ∑ y, U x y = (v:ℤ) * (2*m)^2 + ∑ x, D x := by
    simp [U,sum_add_distrib,sum_sub_distrib]
    rw [vm]
    ring
  have le (x) : ∑ y, L x y ≤ ∑ y, U x y := sum_le_sum fun y _ => bound x y
  have upper := sum_le_sum (s := univ) (fun x _ => le x)
  rw [leftSum,rightSum] at upper
  have lower : (v:ℤ) * (2*m) ≤ ∑ x, D x := by
    have k : 2*m = (((v-1)/2 : ℕ) : ℤ) := by unfold m; omega
    rw [k]
    unfold D
    exact_mod_cast dense
  have energy : ∑ x, (D x - 2*m)^2 =
      (∑ x, D x ^ 2) - 2*(2*m)*(∑ x, D x) + (v:ℤ)*(2*m)^2 := by
    simp_rw [show ∀ x, (D x - 2*m)^2 = D x ^ 2 - 2*(2*m)*D x + (2*m)^2 from
      fun x => by ring, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp
  have pos : 0 ≤ m := by unfold m; positivity
  have nn (x : Fin v) (_ : x ∈ univ) := sq_nonneg (D x - 2*m)
  have z : ∑ x, (D x - 2*m)^2 = 0 := by
    apply le_antisymm _ (sum_nonneg nn)
    rw [energy]
    linarith only [upper,mul_le_mul_of_nonneg_left lower pos]
  have reg (x) : D x = 2*m := by
    have e := (sum_eq_zero_iff_of_nonneg nn).mp z x (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  have tight : ∑ x, ∑ y, L x y = ∑ x, ∑ y, U x y := by
    rw [leftSum,rightSum]
    simp [reg]
  have pair (x y) (hne : x ≠ y) : N x y + A x y = m := by
    have r := (sum_eq_sum_iff_of_le (fun x _ => le x)).mp tight x (mem_univ _)
    have e := (sum_eq_sum_iff_of_le (fun y _ => bound x y)).mp r y (mem_univ _)
    simpa only [L,U,Ne.symm hne,if_false,add_zero] using e
  refine ⟨G,Fintype.card_fin _,?_,?_,?_⟩
  · intro x
    have e := reg x
    unfold D m at e
    omega
  · intro x y h
    have e := pair x y h.ne
    simp only [A,N,m,h,if_true] at e
    omega
  · intro x y h a
    have e := pair x y h
    simp only [A,N,m,a,if_false] at e
    omega

end OMA.R_wp_conference_graph_R2_H2_R1
