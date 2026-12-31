import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Kelly counting on anchor embeddings of order n - 2 transfers anchor uniqueness to J
and normalizes any hypomorphism between G and J to fix both u and v.
-/

namespace OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H1

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2

section Helpers
variable {V : Type} [Fintype V]

private def mkJ (G : SimpleGraph V) (u : V) (t : Equiv.Perm V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y => (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ G.Adj u (t y)))

omit [Fintype V] in
private lemma mkJ_adj_off (G : SimpleGraph V) (u : V) (t : Equiv.Perm V)
    {x y : V} (hx : x ≠ u) (hy : y ≠ u) :
    (mkJ G u t).Adj x y ↔ G.Adj x y := by
  simp only [mkJ, fromRel_adj, hx, hy]
  have sy := G.adj_comm x y
  have hne := fun h : G.Adj x y => h.ne
  tauto

omit [Fintype V] in
private lemma mkJ_adj_u (G : SimpleGraph V) (u : V) (t : Equiv.Perm V)
    {y : V} (hy : y ≠ u) :
    (mkJ G u t).Adj u y ↔ G.Adj u (t y) := by
  simp [mkJ, fromRel_adj, hy, hy.symm]

omit [Fintype V] in
private lemma mkJ_induce_u (G : SimpleGraph V) (u : V) (t : Equiv.Perm V) :
    Nonempty (G.induce {u}ᶜ ≃g (mkJ G u t).induce {u}ᶜ) := by
  refine ⟨⟨Equiv.refl _, ?_⟩⟩
  intro a b
  exact mkJ_adj_off G u t a.2 b.2

omit [Fintype V] in
private lemma mkJ_induce_v (G : SimpleGraph V) {u v : V} (t : Equiv.Perm V)
    (tu : t u = u) (tv : t v = v)
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) :
    Nonempty (G.induce {v}ᶜ ≃g (mkJ G u t).induce {v}ᶜ) := by
  have tsv : t.symm v = v := t.injective (by simp [tv])
  have hts : ∀ x : V, x ∈ ({v}ᶜ : Set V) ↔ t.symm x ∈ ({v}ᶜ : Set V) := by
    intro x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h e => h (t.symm.injective (e.trans tsv.symm)),
           fun h e => h ((congrArg t.symm e).trans tsv)⟩
  refine ⟨⟨Equiv.subtypeEquiv t.symm hts, ?_⟩⟩
  intro a b
  change (mkJ G u t).Adj (t.symm a.1) (t.symm b.1) ↔ G.Adj a.1 b.1
  have tsu : t.symm u = u := t.injective (by simp [tu])
  by_cases hau : a.1 = u
  · rw [hau, tsu]
    by_cases hbu : b.1 = u
    · rw [hbu, tsu]; exact iff_of_false (mkJ G u t).irrefl G.irrefl
    · have htb : t.symm b.1 ≠ u := fun e => hbu (t.symm.injective (e.trans tsu.symm))
      rw [mkJ_adj_u G u t htb, t.apply_symm_apply]
  · by_cases hbu : b.1 = u
    · rw [hbu, tsu]
      have hta : t.symm a.1 ≠ u := fun e => hau (t.symm.injective (e.trans tsu.symm))
      rw [(mkJ G u t).adj_comm, mkJ_adj_u G u t hta, t.apply_symm_apply, G.adj_comm]
    · have hta : t.symm a.1 ≠ u := fun e => hau (t.symm.injective (e.trans tsu.symm))
      have htb : t.symm b.1 ≠ u := fun e => hbu (t.symm.injective (e.trans tsu.symm))
      have hta_v : t.symm a.1 ≠ v := (hts a.1).mp a.2
      have htb_v : t.symm b.1 ≠ v := (hts b.1).mp b.2
      rw [mkJ_adj_off G u t hta htb]
      have h := ht (t.symm a.1) (t.symm b.1) hta hta_v htb htb_v
      simpa only [t.apply_symm_apply] using h.symm

private def Emb (G X : SimpleGraph V) (u v : V) (e : Equiv.Perm V) : Prop :=
  ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (X.Adj (e i) (e j) ↔ G.Adj i j)

private def EmbAt (G X : SimpleGraph V) (u v w : V) (e : Equiv.Perm V) : Prop :=
  (e u = w ∨ e v = w) ∧ Emb G X u v e

private lemma card_embAt_eq (G J : SimpleGraph V) (u v w₁ w₂ : V)
    (φ : G.induce {w₁}ᶜ ≃g J.induce {w₂}ᶜ) :
    (univ.filter (EmbAt G G u v w₁)).card = (univ.filter (EmbAt G J u v w₂)).card := by
  let σ₀ : Equiv.Perm V := Equiv.swap w₁ w₂
  have hσ₀ : σ₀ w₁ = w₂ := Equiv.swap_apply_left w₁ w₂
  obtain ⟨f, fw, fcard, _⟩ := extend_card G J σ₀ w₁ (hσ₀.symm ▸ φ)
  rw [hσ₀] at fw
  let Φ : Equiv.Perm V ≃ Equiv.Perm V :=
    { toFun := fun e => e.trans f
      invFun := fun e => e.trans f.symm
      left_inv := fun e => by ext x; simp
      right_inv := fun e => by ext x; simp }
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv Φ (fun e => ?_))
  change ((e u = w₁ ∨ e v = w₁) ∧ Emb G G u v e) ↔
    ((f (e u) = w₂ ∨ f (e v) = w₂) ∧ Emb G J u v (e.trans f))
  have heq_u : f (e u) = w₂ ↔ e u = w₁ := by rw [← fw]; exact f.injective.eq_iff
  have heq_v : f (e v) = w₂ ↔ e v = w₁ := by rw [← fw]; exact f.injective.eq_iff
  rw [heq_u, heq_v]
  refine and_congr_right fun hor => ?_
  have avoid {z : V} (hzu : z ≠ u) (hzv : z ≠ v) : e z ≠ w₁ := by
    intro hez
    rcases hor with hu | hv
    · exact hzu (e.injective (hez.trans hu.symm))
    · exact hzv (e.injective (hez.trans hv.symm))
  constructor
  · intro he i j hiu hiv hju hjv
    exact (fcard (e i) (e j) (avoid hiu hiv) (avoid hju hjv)).trans (he i j hiu hiv hju hjv)
  · intro he i j hiu hiv hju hjv
    exact (fcard (e i) (e j) (avoid hiu hiv) (avoid hju hjv)).symm.trans (he i j hiu hiv hju hjv)

private lemma sum_embAt (G X : SimpleGraph V) {u v : V} (ne : u ≠ v) :
    (∑ w : V, (univ.filter (EmbAt G X u v w)).card) = 2 * (univ.filter (Emb G X u v)).card := by
  have h1 : ∀ w : V, (univ.filter (EmbAt G X u v w)).card =
      ∑ e : Equiv.Perm V, if (e u = w ∨ e v = w) ∧ Emb G X u v e then 1 else 0 := by
    intro w; rw [sum_boole, Nat.cast_id]; congr 1; ext e; simp [EmbAt]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ e : Equiv.Perm V,
      (∑ w : V, if (e u = w ∨ e v = w) ∧ Emb G X u v e then 1 else 0) =
      if Emb G X u v e then 2 else 0 := by
    intro e
    by_cases he : Emb G X u v e
    · simp only [he, and_true, if_true]
      rw [sum_boole, Nat.cast_id]
      have hset : univ.filter (fun w => e u = w ∨ e v = w) = ({e u, e v} : Finset V) := by
        ext w; simp [eq_comm]
      rw [hset, card_pair (e.injective.ne ne)]
    · simp [he]
  simp_rw [h2]
  have h3 : (∑ e : Equiv.Perm V, if Emb G X u v e then 2 else 0) =
      2 * ∑ e : Equiv.Perm V, if Emb G X u v e then 1 else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> omega
  rw [h3, sum_boole, Nat.cast_id]

end Helpers

end OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1.H1 := by
  open OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H1 in
  open SimpleGraph Finset in
  classical
  intro V _ G u v t _ ne unique tu tv ht _J hyp
  let J := mkJ G u t
  obtain ⟨σ, hc⟩ := hyp
  have hcard_w : ∀ w : V,
      (univ.filter (EmbAt G G u v w)).card = (univ.filter (EmbAt G J u v (σ w))).card := by
    intro w
    obtain ⟨φ⟩ := hc w
    exact card_embAt_eq G J u v w (σ w) φ
  have hsum_G := sum_embAt G G ne
  have hsum_J := sum_embAt G J ne
  have hsum_σ : (∑ w : V, (univ.filter (EmbAt G J u v (σ w))).card) =
      ∑ w : V, (univ.filter (EmbAt G J u v w)).card :=
    Equiv.sum_comp σ (fun w => (univ.filter (EmbAt G J u v w)).card)
  have heq2 : 2 * (univ.filter (Emb G G u v)).card = 2 * (univ.filter (Emb G J u v)).card := by
    rw [← hsum_G, ← hsum_J, ← hsum_σ]
    exact sum_congr rfl fun w _ => hcard_w w
  have hsub : univ.filter (Emb G G u v) ⊆ univ.filter (Emb G J u v) := by
    intro e he
    have heG : Emb G G u v e := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ e, fun i j hiu hiv hju hjv => ?_⟩
    have hor := unique e heG
    have heiu : e i ≠ u := by
      intro h
      rcases hor with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact hiu (e.injective (h.trans hu.symm))
      · exact hiv (e.injective (h.trans hv.symm))
    have heju : e j ≠ u := by
      intro h
      rcases hor with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact hju (e.injective (h.trans hu.symm))
      · exact hjv (e.injective (h.trans hv.symm))
    exact (mkJ_adj_off G u t heiu heju).trans (heG i j hiu hiv hju hjv)
  have hemb_eq : univ.filter (Emb G G u v) = univ.filter (Emb G J u v) :=
    eq_of_subset_of_card_le hsub (by omega)
  have j_unique : ∀ e : Equiv.Perm V, Emb G J u v e →
      (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u) := by
    intro e he
    have hm : e ∈ univ.filter (Emb G J u v) := mem_filter.mpr ⟨mem_univ e, he⟩
    rw [← hemb_eq] at hm
    exact unique e (mem_filter.mp hm).2
  refine ⟨j_unique, ?_⟩
  have hpos_u : 0 < (univ.filter (EmbAt G J u v (σ u))).card := by
    rw [← hcard_w u]
    refine card_pos.mpr ⟨Equiv.refl V, mem_filter.mpr ⟨mem_univ _, Or.inl rfl, ?_⟩⟩
    intro i j _ _ _ _; rfl
  have hpos_v : 0 < (univ.filter (EmbAt G J u v (σ v))).card := by
    rw [← hcard_w v]
    refine card_pos.mpr ⟨Equiv.swap u v, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · exact Or.inl (Equiv.swap_apply_left u v)
    · intro i j hiu hiv hju hjv
      rw [Equiv.swap_apply_of_ne_of_ne hiu hiv, Equiv.swap_apply_of_ne_of_ne hju hjv]
  have mem_uv_of_pos {w : V} (hp : 0 < (univ.filter (EmbAt G J u v w)).card) :
      w = u ∨ w = v := by
    obtain ⟨e, he⟩ := card_pos.mp hp
    obtain ⟨hor, hemb⟩ := (mem_filter.mp he).2
    rcases j_unique e hemb with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hor with h | h <;>
      simp_all
  have hσu : σ u = u ∨ σ u = v := mem_uv_of_pos hpos_u
  have hσv : σ v = u ∨ σ v = v := mem_uv_of_pos hpos_v
  rcases hσu with hu | hu
  · have hv : σ v = v := hσv.resolve_left fun hv => ne.symm (σ.injective (hv.trans hu.symm))
    exact ⟨σ, hu, hv, hc⟩
  · have hv : σ v = u := hσv.resolve_right fun hv => ne (σ.injective (hu.trans hv.symm))
    let σ' : Equiv.Perm V := σ.trans (Equiv.swap u v)
    have hσ'u : σ' u = u := by simp [σ', hu]
    have hσ'v : σ' v = v := by simp [σ', hv]
    refine ⟨σ', hσ'u, hσ'v, fun w => ?_⟩
    by_cases hwu : w = u
    · rw [hwu, hσ'u]; exact mkJ_induce_u G u t
    by_cases hwv : w = v
    · rw [hwv, hσ'v]; exact mkJ_induce_v G t tu tv ht
    have h1 : σ w ≠ u := fun e => hwv (σ.injective (e.trans hv.symm))
    have h2 : σ w ≠ v := fun e => hwu (σ.injective (e.trans hu.symm))
    have hσ'w : σ' w = σ w := Equiv.swap_apply_of_ne_of_ne h1 h2
    rw [hσ'w]
    exact hc w
