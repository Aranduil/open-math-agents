import OMAReductions.R_efx_pareto_optimal_allocation_three_types_of_goods_R1

/-!
# Three types of goods, local Pareto certificates

-- Credit: @iKzN
-- Source: https://arxiv.org/abs/2601.03438 (Open Question 1(b))

Let d > 0 be the surplus of goods over agents. If a Pareto improvement
exists, one involves at most 5d agents. Choose a smallest balanced
coalition containing a fixed strict beneficiary. No proper nonempty
part of this coalition balances separately. If a subtrade on at most
three agents would leave any goods over, giving them to one participant
already yields a small Pareto improvement.

The key estimate H1 uses only three types and nonempty bundles.
If no subtrade of at most three rows fits within its old supply, the
singleton-to-singleton transfers form an acyclic graph on three types.
Give these types increasing potentials in {0,1,2}. A many-to-one row
cannot surrender a good reachable from its new good along that graph.

H2 still requires finding an EFX allocation. Its efficiency test only
examines coalitions of size at most 5d, and for more than three
participants it only needs indecomposable trades. The number of
participants per test is independent of the population at fixed d.
-/
namespace OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1

open Finset OMA.S_efx_pareto_optimal_allocation_three_types_of_goods

private lemma minimal_trade {n : ℕ} (x y : Fin n → Fin 3 → ℕ)
    (all : ∀ c, ∑ i, x i c = ∑ i, y i c) (j : Fin n) :
    let bal (A : Finset (Fin n)) := ∀ c, ∑ i ∈ A, x i c = ∑ i ∈ A, y i c
    ∃ A, j ∈ A ∧ bal A ∧ ∀ U ⊂ A, U.Nonempty → ¬ bal U := by
  classical
  intro bal
  let L := univ.filter fun A => j ∈ A ∧ bal A
  have ne : L.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _,mem_univ _,all⟩⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image L card ne
  obtain ⟨hj,hb⟩ := (mem_filter.mp hA).2
  refine ⟨A,hj,hb,?_⟩
  intro U sub nu bu
  by_cases h : j ∈ U
  · exact (card_lt_card sub).not_ge (hmin U (mem_filter.mpr ⟨mem_univ _,h,bu⟩))
  · have bc : bal (A \ U) := by
      intro c
      have ex := sum_sdiff (f := fun i => x i c) sub.1
      have ey := sum_sdiff (f := fun i => y i c) sub.1
      rw [hb c, bu c] at ex
      exact Nat.add_right_cancel (ex.trans ey.symm)
    exact (card_lt_card (sdiff_ssubset sub.1 nu)).not_ge
      (hmin (A \ U) (mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨hj,h⟩,bc⟩))

private lemma surplus {n : ℕ} {m : Fin 3 → ℕ} {x : Fin n → Fin 3 → ℕ}
    (h : IsCompleteAllocation m x) (pos : ∀ i, 1 ≤ ∑ c, x i c) (A : Finset (Fin n)) :
    (∑ i ∈ A, ∑ c, x i c) - A.card ≤ (∑ c, m c) - n := by
  have total : (∑ i, ∑ c, x i c) = ∑ c, m c := by
    rw [sum_comm]
    exact sum_congr rfl fun c _ => h c
  have add := sum_sdiff (f := fun i => ∑ c, x i c) (subset_univ A)
  have lower := sum_le_sum (s := univ \ A) (fun i _ => pos i)
  rw [total] at add
  simp only [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset (subset_univ A),
    card_univ, Fintype.card_fin] at lower
  omega

/-- A weakly improving partial trade on a tested coalition has no
leftovers. Otherwise give all leftovers to a member of the coalition. -/
private lemma spend {n : ℕ} (x y w : Fin n → Fin 3 → ℕ) (hw : ∀ i c, 0 < w i c)
    (U : Finset (Fin n)) (ne : U.Nonempty) (pos : ∀ i, 1 ≤ ∑ c, y i c)
    (under : ∀ c, ∑ i ∈ U, y i c ≤ ∑ i ∈ U, x i c) :
    let score := fun i (z : Fin 3 → ℕ) => ∑ c, w i c * z c
    (∀ i, score i (x i) ≤ score i (y i)) →
    (∀ z : Fin n → Fin 3 → ℕ, (∀ c, ∑ i ∈ U, x i c = ∑ i ∈ U, z i c) →
      (∀ i ∈ U, 1 ≤ ∑ c, z i c) → (∀ i ∈ U, score i (x i) ≤ score i (z i)) →
      ∀ j ∈ U, score j (z j) ≤ score j (x j)) →
    ∀ c, ∑ i ∈ U, x i c = ∑ i ∈ U, y i c := by
  intro score weak test
  obtain ⟨j,hj⟩ := ne
  let r := fun c => (∑ i ∈ U, x i c) - (∑ i ∈ U, y i c)
  let z := fun i c => y i c + if i = j then r c else 0
  have bal (c) : ∑ i ∈ U, x i c = ∑ i ∈ U, z i c := by
    simp only [z, sum_add_distrib, sum_ite_eq', if_pos hj]
    exact (Nat.add_sub_of_le (under c)).symm
  have ge (i c) : y i c ≤ z i c := Nat.le_add_right _ _
  have small (i) (_ : i ∈ U) : 1 ≤ ∑ c, z i c :=
    (pos i).trans (sum_le_sum fun c _ => ge i c)
  have improve (i) (_ : i ∈ U) : score i (x i) ≤ score i (z i) :=
    (weak i).trans (sum_le_sum fun c _ => Nat.mul_le_mul_left _ (ge i c))
  have top := (test z bal small improve j hj).trans (weak j)
  have eq : score j (z j) = score j (y j) + ∑ c, w j c * r c := by
    simp [score,z,mul_add,sum_add_distrib]
  rw [eq] at top
  intro c
  have hc := single_le_sum (f := fun a => w j a * r a) (fun _ _ => Nat.zero_le _) (mem_univ c)
  have hz : w j c * r c = 0 := by omega
  have hr := (Nat.mul_eq_zero.mp hz).resolve_left (hw j c).ne'
  exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hr) (under c)

/-- A balanced trade with no self-sufficient subtrade of one, two or three
participants has size at most five times its own surplus. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin n)) (x y : Fin n → Fin 3 → ℕ),
    (∀ i ∈ A, 1 ≤ (∑ c, x i c) ∧ 1 ≤ (∑ c, y i c)) →
    (∀ c, ∑ i ∈ A, x i c = ∑ i ∈ A, y i c) →
    (∀ U ⊆ A, U.Nonempty → U.card ≤ 3 →
      ¬ (∀ c, ∑ i ∈ U, y i c ≤ ∑ i ∈ U, x i c)) →
    A.card ≤ 5 * ((∑ i ∈ A, ∑ c, x i c) - A.card)

/-- Find an EFX allocation passing only the bounded local exchange tests. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : Fin 3 → ℕ, (∀ c, 1 ≤ m c) → n < ∑ c, m c →
    let d := (∑ c, m c) - n
    let B := d + 1
    let size := fun z : Fin 3 → ℕ => 1 ≤ (∑ c, z c) ∧ (∑ c, z c) ≤ B
    ∀ w : Fin n → Fin 3 → ℕ, (∀ i c, 0 < w i c ∧ w i c ≤ 3 * B^2) →
      let score := fun i (z : Fin 3 → ℕ) => ∑ c, w i c * z c
      ∃ x, (IsCompleteAllocation m x ∧ ∀ i, size (x i)) ∧
        (∀ i j c, 1 ≤ x j c → score i (x j) ≤ score i (x i) + w i c) ∧
        ∀ A : Finset (Fin n), A.card ≤ 5 * d →
          A.card ≤ max 3 (5 * ((∑ i ∈ A, ∑ c, x i c) - A.card)) →
          ∀ y : Fin n → Fin 3 → ℕ,
          let bal (U : Finset (Fin n)) := ∀ c, ∑ i ∈ U, x i c = ∑ i ∈ U, y i c
          bal A → (A.card ≤ 3 ∨ ∀ U ⊂ A, U.Nonempty → ¬ bal U) →
          (∀ i ∈ A, 1 ≤ ∑ c, y i c) → (∀ i ∈ A, score i (x i) ≤ score i (y i)) →
          ∀ j ∈ A, score j (y j) ≤ score j (x j)

theorem main : H1 → H2 → OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1.H3 := by
  intro bound find n hn m hm more B small w hw score
  obtain ⟨x,hx,efx,test⟩ := find n hn m hm more w hw
  refine ⟨x,hx,efx,?_⟩
  intro y hy weak j
  obtain ⟨A,hj,hb,hu⟩ := minimal_trade x y (fun c => (hx.1 c).trans (hy.1 c).symm) j
  have h : A.card ≤ max 3 (5 * ((∑ i ∈ A, ∑ c, x i c) - A.card)) := by
    by_cases h3 : A.card ≤ 3
    · exact le_max_of_le_left h3
    · refine le_max_of_le_right (bound n A x y
        (fun i _ => ⟨(hx.2 i).1,(hy.2 i).1⟩) hb ?_)
      intro U sub ne smallU under
      apply hu U ⟨sub,fun rev => h3 ((card_le_card rev).trans smallU)⟩ ne
      apply spend x y w (fun i c => (hw i c).1) U ne (fun i => (hy.2 i).1) under weak
      intro z bz
      exact test U (by omega) (le_max_of_le_left smallU) z bz (Or.inl smallU)
  have h' : A.card ≤ 5 * ((∑ c, m c) - n) := by
    have := surplus hx.1 (fun i => (hx.2 i).1) A
    omega
  exact test A h' h y hb (Or.inr hu) (fun i _ => (hy.2 i).1) (fun i _ => weak i) j hj

end OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1
