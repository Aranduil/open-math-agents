import OMAReductions.R_b2_tcs_0771_R1
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon

/-!
Proof of `OMA.R_b2_tcs_0771_R1.H1`: in a tree `T` rooted at `r`, if `S` is a connected vertex
set and `a ∈ S` minimizes `T.dist r`, then for every `x ∈ S` and the unique path `p : T.Walk r x`,
`a ∈ p.support` and every `b ∈ p.support` with `T.dist r a ≤ T.dist r b` belongs to `S`.
-/

namespace OMA.P_b2_tcs_0771_R1_H1

open OMA.S_b2_tcs_0771 SimpleGraph Finset
open scoped Classical

private lemma insidePath {m : ℕ} {T : SimpleGraph (Fin m)} {S : Set (Fin m)}
    (hc : (T.induce S).Connected) {a b : Fin m} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ p : T.Walk a b, p.IsPath ∧ ∀ x ∈ p.support, x ∈ S := by
  obtain ⟨p, hp⟩ := hc.exists_isPath ⟨a, ha⟩ ⟨b, hb⟩
  let f : T.induce S ↪g T := Embedding.induce S
  refine ⟨p.map f.toHom, (Walk.isPath_map_iff_of_injective f.injective).mpr hp, ?_⟩
  intro x hx
  change x ∈ (p.map f.toHom).support at hx
  rw [Walk.support_map] at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact y.property

private lemma isPath_length_eq_dist {m : ℕ} {T : SimpleGraph (Fin m)} (ht : T.IsTree)
    {u v : Fin m} {p : T.Walk u v} (hp : p.IsPath) :
    p.length = T.dist u v := by
  obtain ⟨q, hqlen⟩ := ht.connected.exists_walk_length_eq_dist u v
  have hqp : q.toPath = p := (ht.existsUnique_path u v).unique q.toPath.property hp
  have hsub : p.support.toFinset ⊆ q.support.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    rw [← hqp] at hx
    exact Walk.support_toPath_subset_support q hx
  have hlen_supp : p.support.length ≤ q.support.length := by
    calc p.support.length = p.support.toFinset.card := (List.toFinset_card_of_nodup hp.support_nodup).symm
      _ ≤ q.support.toFinset.card := Finset.card_le_card hsub
      _ ≤ q.support.length := List.toFinset_card_le q.support
  have hle1 : p.length ≤ T.dist u v := by
    rw [Walk.length_support, Walk.length_support] at hlen_supp
    omega
  have hle2 : T.dist u v ≤ p.length := SimpleGraph.dist_le p
  omega

private lemma isPath_append_of_inter_eq {m : ℕ} {T : SimpleGraph (Fin m)}
    {u v w : Fin m} {p : T.Walk u v} {q : T.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ x, x ∈ p.support → x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  have hp_nd : p.support.Nodup := hp.support_nodup
  have hq_nd : (v :: q.support.tail).Nodup := by
    rw [Walk.cons_tail_support]
    exact hq.support_nodup
  have hq_tail_nd : q.support.tail.Nodup := (List.nodup_cons.mp hq_nd).2
  refine List.nodup_append.mpr ⟨hp_nd, hq_tail_nd, ?_⟩
  intro x hxp y hyq hxy
  subst hxy
  have hxv : x = v := hdisj x hxp (List.mem_of_mem_tail hyq)
  subst hxv
  exact (List.nodup_cons.mp hq_nd).1 hyq

private lemma mem_support_takeUntil_lt_dist {m : ℕ} {T : SimpleGraph (Fin m)} (ht : T.IsTree)
    {r u y : Fin m} {p : T.Walk r u} (hp : p.IsPath) (hy : y ∈ p.support) (hne : y ≠ u) :
    T.dist r y < T.dist r u := by
  have hp1 : (p.takeUntil y hy).IsPath := hp.takeUntil hy
  have hp2 : (p.dropUntil y hy).IsPath := hp.dropUntil hy
  have hlen : (p.takeUntil y hy).length + (p.dropUntil y hy).length = p.length := by
    rw [← Walk.length_append, Walk.take_spec p hy]
  have hpos : 0 < (p.dropUntil y hy).length := by
    by_contra h0
    have hz : (p.dropUntil y hy).length = 0 := by omega
    exact hne (Walk.eq_of_length_eq_zero hz)
  rw [← isPath_length_eq_dist ht hp1, ← isPath_length_eq_dist ht hp]
  omega

theorem h1_proof : OMA.R_b2_tcs_0771_R1.H1 := by
  intro m T ht r S hc a ha hmin x hx p hp
  -- Pick u ∈ p.support ∩ S minimizing T.dist r u.
  let F : Finset (Fin m) := univ.filter (fun y => y ∈ p.support ∧ y ∈ S)
  have hxF : x ∈ F := mem_filter.mpr ⟨mem_univ x, p.end_mem_support, hx⟩
  obtain ⟨u, huF, humin⟩ := exists_min_image F (T.dist r) ⟨x, hxF⟩
  obtain ⟨hu_supp, huS⟩ := (mem_filter.mp huF).2
  -- Show u = a by concatenating p.takeUntil u with the path inside S from u to a.
  have hua : u = a := by
    let p₁ : T.Walk r u := p.takeUntil u hu_supp
    have hp₁ : p₁.IsPath := hp.takeUntil hu_supp
    obtain ⟨q, hq, hqS⟩ := insidePath hc huS ha
    have hdisj : ∀ y, y ∈ p₁.support → y ∈ q.support → y = u := by
      intro y hyp₁ hyq
      by_contra hne
      have hy_supp : y ∈ p.support := Walk.support_takeUntil_subset_support p hu_supp hyp₁
      have hyS : y ∈ S := hqS y hyq
      have hyF : y ∈ F := mem_filter.mpr ⟨mem_univ y, hy_supp, hyS⟩
      have hlt : T.dist r y < T.dist r u := mem_support_takeUntil_lt_dist ht hp₁ hyp₁ hne
      exact not_lt_of_ge (humin y hyF) hlt
    have hw : (p₁.append q).IsPath := isPath_append_of_inter_eq hp₁ hq hdisj
    have hdist_eq : T.dist r a = T.dist r u + q.length := by
      rw [← isPath_length_eq_dist ht hw, Walk.length_append, isPath_length_eq_dist ht hp₁]
    have hle : T.dist r a ≤ T.dist r u := hmin u huS
    have hq0 : q.length = 0 := by omega
    exact Walk.eq_of_length_eq_zero hq0
  have ha_supp : a ∈ p.support := hua ▸ hu_supp
  refine ⟨ha_supp, ?_⟩
  intro b hb_supp hdist_le
  let p_ra : T.Walk r a := p.takeUntil a ha_supp
  let p_ax : T.Walk a x := p.dropUntil a ha_supp
  have hp_ra : p_ra.IsPath := hp.takeUntil ha_supp
  have hp_ax : p_ax.IsPath := hp.dropUntil ha_supp
  obtain ⟨q_ax, hq_ax, hq_axS⟩ := insidePath hc ha hx
  have hax_eq : p_ax = q_ax := (ht.existsUnique_path a x).unique hp_ax hq_ax
  have hb_or : b ∈ p_ra.support ∨ b ∈ p_ax.support := by
    have hspec : p = p_ra.append p_ax := (Walk.take_spec p ha_supp).symm
    rw [hspec, Walk.support_append, List.mem_append] at hb_supp
    rcases hb_supp with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  rcases hb_or with hb_ra | hb_ax
  · by_cases hba : b = a
    · exact hba ▸ ha
    · exfalso
      have hlt : T.dist r b < T.dist r a := mem_support_takeUntil_lt_dist ht hp_ra hb_ra hba
      omega
  · exact hq_axS b (hax_eq ▸ hb_ax)

end OMA.P_b2_tcs_0771_R1_H1

theorem OMA.solution : OMA.R_b2_tcs_0771_R1.H1 :=
  OMA.P_b2_tcs_0771_R1_H1.h1_proof
