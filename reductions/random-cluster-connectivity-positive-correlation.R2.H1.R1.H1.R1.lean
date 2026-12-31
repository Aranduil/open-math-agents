import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H1_R1

-- Reduction random-cluster-connectivity-positive-correlation.R2.H1.R1.H1.R1 of step random-cluster-connectivity-positive-correlation.R2.H1.R1.H1
-- Credit: @iKzN, AI-assisted with OpenAI Codex.
-- Source: arXiv:2610.00549, Conjecture 6.3. We use the sparse layer of
-- @Magicalliuning and the forest and color lemmas of @0thomas (R2).

/-!
Add the two marked nonedges e and f. The augmented graph has 2r - 1 edges.
In a partition into forests exactly one side spans (H1). Count these spanning
sides T, and distinguish the ones separating the marks. There is also a
correction U: the two marks can each be put in one color separately but form
a cycle together. Charge one unit for each such unicyclic side with forest
complement. H2 asks if these units cover the excess of separating over
nonseparating partitions. The insertion identity below works without sparsity.
-/

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R1

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open OMA.R_random_cluster_connectivity_positive_correlation_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ (n : ℕ) (K : Finset (Sym2 (Fin n))) (e f : Sym2 (Fin n)),
    e ∈ K → f ∈ K → K.card + 2 * CC K + 1 = 2 * n →
    let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
    let χ := fun A : Finset (Sym2 (Fin n)) => if (e ∈ A ↔ f ∈ A) then (1:ℤ) else -1
    (∑ A ∈ K.powerset with F A ∧ F (K \ A), χ A) =
      2 * ∑ A ∈ K.powerset with F A ∧ F (K \ A) ∧ CC A = CC K, χ A

def H2 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      CE a b H → CE c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        n + CC H) →
      (∀ P ⊂ H, 2 ≤ P.card → CE a b (H \ P) → CE c d (H \ P) →
        CC P + CC (H \ P) + 1 < n + CC H) →
      H.card ≤ 3 * (H.card + CC H - n) + 1 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U)) →
      3 < H.card + CC H - n →
      H.card + 2 * CC H + 3 = 2 * n →
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC P ≤ 2 * n) →
      let e := s(a,b)
      let f := s(c,d)
      let K := insert e (insert f H)
      let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
      let T := K.powerset.filter fun A => F A ∧ F (K \ A) ∧ CC A = CC K
      let U := K.powerset.filter fun A =>
        e ∈ A ∧ f ∈ A ∧ ¬ F A ∧ F (A.erase e) ∧ F (A.erase f) ∧ F (K \ A)
      2 * (T.filter fun A => ¬ (e ∈ A ↔ f ∈ A)).card ≤ T.card + U.card

section

lemma flip_sum {α : Type*} [DecidableEq α] (K : Finset α) (g : Finset α → Finset α → ℤ) :
    (∑ A ∈ K.powerset, g A (K \ A)) = ∑ A ∈ K.powerset, g (K \ A) A := by
  refine sum_bij' (fun A _ => K \ A) (fun A _ => K \ A)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro A h
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)]

lemma filter_count {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ A ∈ T, if p A then (1:ℤ) else 0) = ((T.filter p).card : ℤ) := by
  rw [← sum_filter]
  simp

set_option maxHeartbeats 1400000 in
lemma marked_insert {n : ℕ} (H : Finset (Sym2 (Fin n))) (a b c d : Fin n)
    (hne : s(a,b) ≠ s(c,d)) (he : s(a,b) ∉ H) (hf : s(c,d) ∉ H) :
    let e := s(a,b)
    let f := s(c,d)
    let K := insert e (insert f H)
    let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
    let χ := fun A : Finset (Sym2 (Fin n)) => if (e ∈ A ↔ f ∈ A) then (1:ℤ) else -1
    let U := K.powerset.filter fun A =>
      e ∈ A ∧ f ∈ A ∧ ¬ F A ∧ F (A.erase e) ∧ F (A.erase f) ∧ F (K \ A)
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    (∑ A ∈ H.powerset with F A ∧ F (H \ A),
      (x A - x (H \ A)) * (y A - y (H \ A))) =
    (∑ A ∈ K.powerset with F A ∧ F (K \ A), χ A) + 2 * (U.card : ℤ) := by
  intro e f K F χ U x y
  let D (A B : Finset (Sym2 (Fin n))) : ℤ :=
    if e ∈ A ∧ f ∈ A ∧ ¬ F A ∧ F (A.erase e) ∧ F (A.erase f) ∧ F B then 1 else 0
  let W (A B : Finset (Sym2 (Fin n))) : ℤ :=
    (if F A ∧ F B then χ A else 0) + (D A B + D B A)
  have hD : (∑ A ∈ K.powerset, D A (K \ A)) = (U.card : ℤ) := by
    exact filter_count K.powerset (fun A => e ∈ A ∧ f ∈ A ∧ ¬ F A ∧
      F (A.erase e) ∧ F (A.erase f) ∧ F (K \ A))
  have hw : (∑ A ∈ K.powerset, W A (K \ A)) =
      (∑ A ∈ K.powerset with F A ∧ F (K \ A), χ A) + 2 * (U.card : ℤ) := by
    unfold W
    rw [sum_add_distrib, sum_add_distrib, ← flip_sum K D, hD, two_mul, sum_filter]
  rw [← hw, sum_filter]
  have ne : e ≠ f := hne
  have he' : e ∉ insert f H := by simp [ne, show e ∉ H from he]
  change f ∉ H at hf
  unfold K
  rw [sum_two_colors he' W, sum_two_colors hf (fun A B => W A (insert e B)),
    sum_two_colors hf (fun A B => W (insert e A) B),
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun A ha => ?_
  let B := H \ A
  change (if F A ∧ F B then (x A - x B) * (y A - y B) else 0) =
    W A (insert e (insert f B)) + W (insert f A) (insert e B) +
    (W (insert e A) (insert f B) + W (insert e (insert f A)) B)
  have hA := mem_powerset.mp ha
  have hB : B ⊆ H := sdiff_subset
  have ea : e ∉ A := fun h => he (hA h)
  have eb : e ∉ B := fun h => he (hB h)
  have fa : f ∉ A := fun h => hf (hA h)
  have fb : f ∉ B := fun h => hf (hB h)
  have erase_ok {X : Finset (Sym2 (Fin n))} {t} (h : F X) (ht : t ∈ X) :
      F (X.erase t) := by
    have hc : Nat.card (Fin n) = n := by simp
    have h' : X.card + CC X = Nat.card (Fin n) := h.trans hc.symm
    simpa only [F, hc] using forest_erase h' ht
  have both (X : Finset (Sym2 (Fin n))) (ex : e ∉ X) (fx : f ∉ X)
      (h : F (insert e (insert f X))) : F (insert e X) ∧ F (insert f X) := by
    constructor
    · have hp := erase_ok h (show f ∈ insert e (insert f X) by simp)
      rwa [insert_comm, erase_insert (by simp [ne.symm, fx])] at hp
    · have hp := erase_ok h (mem_insert_self _ _)
      rwa [erase_insert (by simp [ne, ex])] at hp
  have sameA : W (insert e (insert f A)) B =
      if F (insert e A) ∧ F (insert f A) ∧ F B then 1 else 0 := by
    have h₁ : (insert e (insert f A)).erase e = insert f A :=
      erase_insert (by simp [ne, ea])
    have h₂ : (insert e (insert f A)).erase f = insert e A := by
      rw [insert_comm, erase_insert (by simp [ne.symm, fa])]
    by_cases h : F (insert e (insert f A))
    · obtain ⟨p,q⟩ := both A ea fa h
      simp [W, D, χ, p, q, h, eb]
    · simp [W, D, h, h₁, h₂, eb, and_left_comm]
  have sameB : W A (insert e (insert f B)) =
      if F A ∧ F (insert e B) ∧ F (insert f B) then 1 else 0 := by
    have h₁ : (insert e (insert f B)).erase e = insert f B :=
      erase_insert (by simp [ne, eb])
    have h₂ : (insert e (insert f B)).erase f = insert e B := by
      rw [insert_comm, erase_insert (by simp [ne.symm, fb])]
    by_cases h : F (insert e (insert f B))
    · obtain ⟨p,q⟩ := both B eb fb h
      simp [W, D, χ, p, q, h, ea, fa]
    · simp [W, D, h, h₁, h₂, ea, and_left_comm, and_comm]
  have mixA : W (insert e A) (insert f B) =
      if F (insert e A) ∧ F (insert f B) then -1 else 0 := by
    simp [W, D, χ, ne, ne.symm, fa, eb]
  have mixB : W (insert f A) (insert e B) =
      if F (insert f A) ∧ F (insert e B) then -1 else 0 := by
    simp [W, D, χ, ne, ne.symm, ea, fb]
  have ext (X : Finset (Sym2 (Fin n))) (u v : Fin n) (hu : s(u,v) ∉ X) :
      F (insert s(u,v) X) ↔ F X ∧ ¬ CE u v X := by
    simpa only [F, Nat.card_eq_fintype_card, Fintype.card_fin] using forest_extend X u v hu
  rw [sameB, mixB, mixA, sameA]
  simp only [e, f, ext A a b ea, ext A c d fa, ext B a b eb, ext B c d fb]
  by_cases p : F A
  · by_cases q : F B
    · simp only [x, y, p, q, true_and, and_true, if_true]
      by_cases p₁ : CE a b A <;> by_cases p₂ : CE c d A <;>
        by_cases q₁ : CE a b B <;> by_cases q₂ : CE c d B <;> norm_num [p₁,p₂,q₁,q₂]
    · simp [q]
  · simp [p]

end

theorem main : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1.H1 := by
  intro half bound n H a b c d hab hcd hne he hf hx hy br deg cut sep den piv lb sz sp
  specialize bound n H a b c d hab hcd hne he hf hx hy br deg cut sep den piv lb sz sp
  let e := s(a,b)
  let f := s(c,d)
  let K := insert e (insert f H)
  let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
  let χ := fun A : Finset (Sym2 (Fin n)) => if (e ∈ A ↔ f ∈ A) then (1:ℤ) else -1
  let T := K.powerset.filter fun A => F A ∧ F (K \ A) ∧ CC A = CC K
  let U := K.powerset.filter fun A =>
    e ∈ A ∧ f ∈ A ∧ ¬ F A ∧ F (A.erase e) ∧ F (A.erase f) ∧ F (K \ A)
  let L := T.filter fun A => ¬ (e ∈ A ↔ f ∈ A)
  change 2 * L.card ≤ T.card + U.card at bound
  have hk : K.card + 2 * CC K + 1 = 2 * n := by
    have h₁ := count_insert H c d
    have h₂ := count_insert (insert s(c,d) H) a b
    rw [if_pos hy, add_zero] at h₁
    rw [if_pos (inc_conn (subset_insert _ H) hx), add_zero, h₁] at h₂
    unfold K e f
    rw [card_insert_of_notMem (by simp [hne, he]), card_insert_of_notMem hf, h₂]
    omega
  have hhalf := half n K e f (by simp [K]) (by simp [K]) hk
  change (∑ A ∈ K.powerset with F A ∧ F (K \ A), χ A) = 2 * ∑ A ∈ T, χ A at hhalf
  have hs : (∑ A ∈ T, χ A) = (T.card : ℤ) - 2 * L.card := by
    have hp (A) : χ A = 1 - 2 * (if ¬ (e ∈ A ↔ f ∈ A) then (1:ℤ) else 0) := by
      by_cases h : e ∈ A ↔ f ∈ A <;> norm_num [χ,h]
    simp only [hp, sum_sub_distrib, ← mul_sum, sum_const]
    rw [filter_count T (fun A => ¬ (e ∈ A ↔ f ∈ A))]
    simp [L]
  have hi := marked_insert H a b c d hne he hf
  dsimp only at hi ⊢
  rw [hi, hhalf, hs]
  change 0 ≤ 2 * ((T.card : ℤ) - 2 * L.card) + 2 * U.card
  omega

end OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R1
