import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Every odd cubic permutation graph (two disjoint odd cycles of equal length 2 * k + 1 joined by
a perfect matching induced by a permutation) admits a five-perfect-matching cover.
The proof takes the cross-matching together with four matchings using one cross-edge each,
selected by the pigeonhole principle on Fin (2 * k + 1) x Fin (2 * k + 1).
The vertex set is identified with Bool x Fin (2 * k + 1) (side, position), so that both cycles
are treated at once, and each perfect matching is given by an involution.
-/

namespace OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3

open SimpleGraph BergeFulkersonConjecture Finset

variable {k : ℕ}

/-- The near-perfect matching of the odd cycle that misses `0`. -/
def q (d : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨if d.val % 2 = 1 then d.val + 1 else d.val - 1, by split_ifs <;> omega⟩

/-- The near-perfect matching of the odd cycle that misses `u`. -/
def p (u a : Fin (2 * k + 1)) : Fin (2 * k + 1) := q (a - u) + u

lemma pp (u : Fin (2 * k + 1)) : Function.Involutive (p u) := fun a => by
  have h : ∀ d : Fin (2 * k + 1), q (q d) = d := fun d => by
    ext; simp only [q]; split_ifs <;> omega
  simp [p, h]

lemma p_eq (u a : Fin (2 * k + 1)) : p u a = u ↔ a = u :=
  (pp u).injective.eq_iff' (by rw [p, sub_self]; exact zero_add u)

lemma p_odd {u a : Fin (2 * k + 1)} (h : (a - u).val % 2 = 1) : p u a = a + 1 := by
  have : q (a - u) = a - u + 1 := by
    ext
    rw [Fin.val_add_one, if_neg fun e => by simp [e] at h]
    exact if_pos h
  rw [p, this, add_right_comm, sub_add_cancel]

lemma p_adj {V : Type} {G : SimpleGraph V} {e : Fin (2 * k + 1) → V}
    (he : ∀ a, G.Adj (e a) (e (a + 1))) {u a : Fin (2 * k + 1)} (h : a ≠ u) :
    G.Adj (e a) (e (p u a)) := by
  by_cases h' : (a - u).val % 2 = 1
  · rw [p_odd h']; exact he a
  · have := Fin.val_ne_zero_iff.2 (sub_ne_zero.2 h)
    have h2 : p u (p u a) = p u a + 1 := p_odd (by simp [p, q, h']; omega)
    rw [pp] at h2
    have h3 := he (p u a)
    rw [← h2] at h3
    exact h3.symm

lemma card_odd (u : Fin (2 * k + 1)) : #{i | (i - u).val % 2 = 1} = k := by
  refine (card_equiv (Equiv.subRight u) (t := {d | d.val % 2 = 1}) (by simp)).trans ?_
  rw [card_filter, Fin.sum_univ_eq_sum_range fun d => if d % 2 = 1 then 1 else 0, ← card_filter,
    ← Nat.count_eq_card_filter_range]
  exact (Nat.count_modEq_card _ two_pos 1).trans (by simp [Nat.add_mod, Nat.add_div])

lemma union_gt {u v : Fin (2 * k + 1)} (h : u ≠ v) :
    k < #{i | (i - u).val % 2 = 1 ∨ (i - v).val % 2 = 1} := by
  wlog h' : (v - u).val % 2 = 1 generalizing u v
  · simpa only [or_comm] using this h.symm (by
      rw [← neg_sub v u, Fin.val_neg, if_neg (sub_ne_zero.2 h.symm)]; omega)
  refine (card_odd v).symm.trans_lt (card_lt_card
    ((ssubset_iff_of_subset (monotone_filter_right _ fun _ _ => Or.inr)).2 ⟨v, ?_, ?_⟩)) <;>
    simp [h']

lemma big (hk : 1 ≤ k) (τ : Equiv.Perm (Fin (2 * k + 1))) :
    (2 * k + 1) * (k + 1) ≤ ∑ j, #{i | (i - τ j).val % 2 = 1 ∨ (i - τ (j + 1)).val % 2 = 1} := by
  have h (j : Fin (2 * k + 1)) : j ≠ j + 1 := fun h => by
    rw [left_eq_add, Fin.one_eq_zero_iff] at h; omega
  calc (2 * k + 1) * (k + 1) = ∑ _j : Fin (2 * k + 1), (k + 1) := by simp
    _ ≤ _ := sum_le_sum fun j _ => union_gt (τ.injective.ne (h j))

theorem proof :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro V _ _ G _ hcub ⟨k, e1, e2, π, hk, hdisj, hcover, hadj⟩
  let E : Bool × Fin (2 * k + 1) ≃ V := (Equiv.boolProdEquivSum _).trans <|
    Equiv.ofBijective (Sum.elim e1 e2) ⟨e1.injective.sumElim e2.injective fun a b =>
      disjoint_iff_ne.1 hdisj _ (mem_image_of_mem _ (mem_univ a)) _ (mem_image_of_mem _ (mem_univ b)),
      fun v => by simpa using hcover v⟩
  let σ : Bool → Equiv.Perm (Fin (2 * k + 1)) := fun s => cond s π 1
  let c (x : Bool × Fin (2 * k + 1)) := (!x.1, σ (!x.1) ((σ x.1).symm x.2))
  let g (u) (x : Bool × Fin (2 * k + 1)) := if x.2 = σ x.1 u then c x else (x.1, p (σ x.1 u) x.2)
  have hc : Function.Involutive c := fun x => by simp [c]
  have hg : ∀ u, Function.Involutive (g u) := fun u ⟨s, a⟩ => by
    by_cases h : a = σ s u <;> simp [g, c, h, p_eq, pp _ _]
  have hcyc : ∀ s a, G.Adj (E (s, a)) (E (s, a + 1)) :=
    Bool.forall_bool.2 ⟨fun a => (hadj a).1, fun a => (hadj a).2.1⟩
  have hcross : ∀ x, G.Adj (E x) (E (c x)) := by
    rintro ⟨_ | _, a⟩
    · exact (hadj a).2.2
    · have := (hadj (π.symm a)).2.2.symm
      rwa [π.apply_symm_apply] at this
  have hgadj : ∀ u x, G.Adj (E x) (E (g u x)) := fun u x => by
    dsimp only [g]
    split_ifs with h
    exacts [hcross x, p_adj (hcyc x.1) h]
  have hnb : ∀ x y, G.Adj (E x) (E y) → y = (x.1, x.2 + 1) ∨ y = (x.1, x.2 - 1) ∨ y = c x := by
    intro x y h
    have h2 : x.2 + 1 ≠ x.2 - 1 := fun h => by
      have := congrArg Fin.val h
      rw [Fin.val_add_one, Fin.coe_sub_one] at this
      split_ifs at this <;> simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero] at * <;> omega
    have : {E (x.1, x.2 + 1), E (x.1, x.2 - 1), E (c x)} = G.neighborFinset (E x) := by
      refine eq_of_subset_of_card_le ?_ ?_
      · have h' := (hcyc x.1 (x.2 - 1)).symm
        rw [sub_add_cancel] at h'
        simp [insert_subset_iff, hcyc, hcross, h']
      · rw [card_neighborFinset_eq_degree, hcub (E x)]
        refine (card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩).ge <;> simp [c, h2]
    rw [← G.mem_neighborFinset, ← this] at h
    simpa using h
  have cov (i t : Fin (2 * k + 1)) (h : t ≠ i) : (t - i).val % 2 = 1 ∨ (t - (i + 1)).val % 2 = 1 := by
    have := Fin.val_ne_zero_iff.2 (sub_ne_zero.2 h)
    rw [← sub_sub, Fin.coe_sub_one, if_neg (sub_ne_zero.2 h)]
    omega
  have gen (i x y a : Fin (2 * k + 1)) (h : (i - x).val % 2 = 1 ∨ (i - y).val % 2 = 1) :
      (a - i).val % 2 = 1 ∨ (a - (i + 1)).val % 2 = 1 ∨ (a - x).val % 2 = 1 ∨
        (a - y).val % 2 = 1 := by
    by_cases ha : a = i
    · exact .inr (.inr (ha ▸ h))
    · exact (cov i a ha).imp_right .inl
  obtain ⟨⟨i, j⟩, h⟩ := inter_nonempty_of_card_lt_card_add_card (s := univ)
    (t := {x : Fin (2 * k + 1) × Fin (2 * k + 1) |
      (x.1 - π.symm x.2).val % 2 = 1 ∨ (x.1 - π.symm (x.2 + 1)).val % 2 = 1})
    (u := {x | (x.2 - π x.1).val % 2 = 1 ∨ (x.2 - π (x.1 + 1)).val % 2 = 1})
    (subset_univ _) (subset_univ _) (by
      rw [card_filter, card_filter, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      simp only [← card_filter, card_univ, Fintype.card_prod, Fintype.card_fin]
      nlinarith [big hk π.symm, big hk π])
  rw [mem_inter, mem_filter, mem_filter] at h
  let f := ![i, i + 1, π.symm j, π.symm (j + 1)]
  have hf : ∀ s a, ∃ t, (a - σ s (f t)).val % 2 = 1 := Bool.forall_bool.2
    ⟨fun a => by
      rcases gen i _ _ a h.1.2 with h | h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩], fun a => by
      rcases gen j _ _ a h.2.2 with h | h | h | h
      exacts [⟨2, by simpa [f, σ]⟩, ⟨3, by simpa [f, σ]⟩, ⟨0, h⟩, ⟨1, h⟩]⟩
  let F : Fin 5 → Bool × Fin (2 * k + 1) → Bool × Fin (2 * k + 1) := Fin.cons c fun t => g (f t)
  have hF : ∀ t, Function.Involutive (F t) := Fin.cases hc fun t => hg (f t)
  have hFadj : ∀ t x, G.Adj (E x) (E (F t x)) := Fin.cases hcross fun t => hgadj (f t)
  have hFcov : ∀ x y, G.Adj (E x) (E y) → ∃ t, F t x = y := by
    intro x y h
    have step (u s a) (h : (a - σ s u).val % 2 = 1) : g u (s, a) = (s, a + 1) := by
      have : a ≠ σ s u := fun e => by simp [e] at h
      simp [g, this, p_odd h]
    rcases hnb x y h with rfl | rfl | rfl
    · obtain ⟨t, ht⟩ := hf x.1 x.2
      exact ⟨t.succ, step _ _ _ ht⟩
    · obtain ⟨t, ht⟩ := hf x.1 (x.2 - 1)
      exact ⟨t.succ, (hg _).eq_iff.2 (by rw [step _ _ _ ht, sub_add_cancel])⟩
    · exact ⟨0, rfl⟩
  refine ⟨fun t => ⟨Set.univ, fun v w => F t (E.symm v) = E.symm w, fun {v w} h => ?_,
      fun _ => trivial, ⟨fun v w h => ?_⟩⟩,
    fun t => Subgraph.isPerfectMatching_iff.2 fun v =>
      ⟨E (F t (E.symm v)), (E.symm_apply_apply _).symm, fun w h => ?_⟩,
    Sym2.ind fun v w h => hFcov _ _ (by simpa)⟩
  · simpa [h] using hFadj t (E.symm v)
  · rw [← h, hF t]
  · rw [h, E.apply_symm_apply]

end OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 :=
  OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3.proof
