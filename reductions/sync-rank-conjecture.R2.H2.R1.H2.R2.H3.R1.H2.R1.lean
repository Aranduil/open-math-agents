import OMAReductions.R_sync_rank_conjecture_R2_H2_R1_H2_R2_H3_R1

-- Credit: @iKzN with OpenAI Codex
-- Source: https://arxiv.org/abs/2511.09703 (rank conjecture)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401520
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404206
-- The budget is due to @Cube-Oakley. The routing argument builds on
-- work attributed there to @remuonageru.

/-
Use the distance to the nearest minimum class in the kernel graph.
If every large class reaches a triple in R steps, H1 replaces 2l in
the earlier length bound by l+R. The difference matters, for example,
when n=154, r=50, l=2 and R=1. The test costs 721 instead of 824
against a budget of 729. This compares the two numerical criteria.
It does not assert existence of an automaton satisfying all of H2.
-/

open OMA.S_sync_rank_conjecture Finset
namespace OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R2_H3_R1_H2_R1

/-- Route each large class to a minimum class in at most R letters.
Only the interpolation term needs the number l of large classes. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)) (d R : ℕ), 2 ≤ d →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ x y, (∃ w, act δ w x = act δ w y) → act δ m x = act δ m y) →
    let I := univ.image (act δ m)
    let C := fun i => univ.filter fun x => act δ m x = i
    (∀ i ∈ I, d ≤ (C i).card) → (∃ i ∈ I, (C i).card = d) →
    (∀ i ∈ I, d < (C i).card → ∃ b, ∃ v : List (Fin k), act δ m b = i ∧
        v.length ≤ R ∧ (C (act δ m (act δ v b))).card = d) →
    let l := (I.filter fun i => d < (C i).card).card
    ∃ w : List (Fin k), w.length ≤ 1 + (n - d * rank δ m) + l + R ∧
      ∃ i ∈ I, ((univ.image (act δ w)).filter fun x => act δ m x = i).card < d

/-- Some large class has no route to a triple within the remaining
budget. The condition quantifies over every starting point and word. -/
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
    (let I := univ.image (act δ m)
     let C := fun i => univ.filter fun x => act δ m x = i
     let r := rank δ m
     let l := (I.filter fun i => 3 < (C i).card).card
     ∃ i ∈ I, 3 < (C i).card ∧
       ∀ b, act δ m b = i → ∀ v : List (Fin k),
       (n-r-1)*(n-3*r+l+v.length) ≤ (n-r-n/2)*(n/2-r) →
       3 < (C (act δ m (act δ v b))).card) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

theorem main : H1 → H2 → OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R2_H3_R1.H2 := by
  intro test rest n k δ m hm r2 above hc hit miss ob range strict many fixed low tall branch
  refine rest n k δ m hm r2 above hc hit miss ob range strict many fixed low tall branch ?_
  let I := univ.image (act δ m)
  let C := fun i => univ.filter fun x => act δ m x = i
  let r := rank δ m
  let l := (I.filter fun i => 3 < (C i).card).card
  let B := (n-r-n/2)*(n/2-r)
  change ∃ i ∈ I, 3 < (C i).card ∧
    ∀ b, act δ m b = i → ∀ v : List (Fin k), (n-r-1)*(n-3*r+l+v.length) ≤ B →
      3 < (C (act δ m (act δ v b))).card
  by_contra! deny
  have close (i) (hi : i ∈ I) (big : 3 < (C i).card) :
      ∃ b, ∃ v : List (Fin k), act δ m b = i ∧
        (n-r-1)*(n-3*r+l+v.length) ≤ B ∧ (C (act δ m (act δ v b))).card = 3 := by
    obtain ⟨b,hb,v,pay,le⟩ := deny i hi big
    exact ⟨b,v,hb,pay,le.antisymm (low _ (mem_image_of_mem _ (mem_univ _)))⟩
  have pos : 0 < n-r-1 := by unfold r; omega
  let R := B/(n-r-1) - (n-3*r+l)
  obtain ⟨j,hj,h5⟩ := tall
  obtain ⟨b,u,_,paid,eq⟩ := close j hj (lt_of_lt_of_le (by decide : 3 < 5) h5)
  have tri : ∃ i ∈ I, (C i).card = 3 :=
    ⟨act δ m (act δ u b),mem_image_of_mem _ (mem_univ _),eq⟩
  have base : n-3*r+l+u.length ≤ B/(n-r-1) :=
    (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact paid)
  have cover (i) (hi : i ∈ I) (big : 3 < (C i).card) :
      ∃ b, ∃ v : List (Fin k), act δ m b = i ∧
        v.length ≤ R ∧ (C (act δ m (act δ v b))).card = 3 := by
    obtain ⟨x,v,hx,pay,he⟩ := close i hi big
    have le : n-3*r+l+v.length ≤ B/(n-r-1) :=
      (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact pay)
    exact ⟨x,v,hx,by unfold R; omega,he⟩
  obtain ⟨v,len,i,hi,lt⟩ := test n k δ m 3 R (by decide) hc fixed low tri cover
  have cost : (n-r-1)*(v.length-1) ≤ B := by
    rw [Nat.mul_comm]
    apply (Nat.le_div_iff_mul_le pos).mp
    change v.length ≤ 1 + (n-3*r) + l + R at len
    unfold R at len
    omega
  exact (not_lt_of_ge (many m rfl v cost i hi)) lt

end OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R2_H3_R1_H2_R1
