import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1

-- Proof of random-cluster-connectivity-positive-correlation.R2.H1.R1.H2.R1.H1
-- Unique path characterization in forests via edge-removal disconnection.

open Finset
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open OMA.R_random_cluster_connectivity_positive_correlation_R2 (count_empty count_insert)

namespace OMA.P_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1_H1

private lemma card_add_cc_ge (n : ℕ) (A : Finset (Sym2 (Fin n))) :
    n ≤ A.card + CC A := by
  induction A using Finset.induction_on with
  | empty =>
    rw [card_empty, zero_add, count_empty, Nat.card_eq_fintype_card, Fintype.card_fin]
  | @insert e A he ih =>
    rw [card_insert_of_notMem he]
    induction e using Sym2.ind with
    | _ u v =>
      have hc := count_insert A u v
      by_cases huv : CE u v A
      · rw [if_pos huv, add_zero] at hc
        omega
      · rw [if_neg huv] at hc
        omega

private lemma forest_erase_not_conn {n : ℕ} {A : Finset (Sym2 (Fin n))}
    (hA : A.card + CC A = n) {u v : Fin n} (hmem : s(u, v) ∈ A) :
    ¬ CE u v (A.erase s(u, v)) := by
  intro huv
  have hge := card_add_cc_ge n (A.erase s(u, v))
  have hins : insert s(u, v) (A.erase s(u, v)) = A := insert_erase hmem
  have hcard : (A.erase s(u, v)).card + 1 = A.card := card_erase_add_one hmem
  have hc := count_insert (A.erase s(u, v)) u v
  rw [hins, if_pos huv, add_zero] at hc
  omega

private lemma walk_edge_mem {n : ℕ} {A : Finset (Sym2 (Fin n))} {a b : Fin n}
    (w : (spanningGraph A).Walk a b) {e : Sym2 (Fin n)} (he : e ∈ w.edges) :
    e ∈ A := by
  induction w with
  | nil => simp at he
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hp
    · exact hadj.1
    · exact ih hp

private lemma mem_support_of_sym2_mem_edges {n : ℕ} {A : Finset (Sym2 (Fin n))} {a b x y : Fin n}
    (w : (spanningGraph A).Walk a b) (he : s(x, y) ∈ w.edges) :
    x ∈ w.support := by
  induction w with
  | nil => simp at he
  | @cons u v z _ p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with h | hp
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr p.start_mem_support
    · exact Or.inr (ih hp)

private lemma walk_reachable_subset {n : ℕ} {A B : Finset (Sym2 (Fin n))} {a b : Fin n}
    (w : (spanningGraph A).Walk a b) (hsub : ∀ e ∈ w.edges, e ∈ B) :
    CE a b B := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj p ih =>
    have hne := hadj.2
    have he := hsub s(u, v) (by simp)
    have hadj' : (spanningGraph B).Adj u v := ⟨he, hne⟩
    exact (SimpleGraph.Adj.reachable hadj').trans (ih fun e h => hsub e (by simp [h]))

private lemma walk_transfer_eq {n : ℕ} {A B : Finset (Sym2 (Fin n))} {a b : Fin n}
    (w : (spanningGraph A).Walk a b) (hsub : ∀ e ∈ w.edges, e ∈ B) :
    ∃ w' : (spanningGraph B).Walk a b, w'.support = w.support ∧ w'.edges = w.edges := by
  induction w with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons x y z hadj p ih =>
    obtain ⟨p', hs, he⟩ := ih fun e h => hsub e (by simp [h])
    have hne : x ≠ y := hadj.2
    have hmem : s(x, y) ∈ B := hsub _ (by simp)
    have hadj' : (spanningGraph B).Adj x y := ⟨hmem, hne⟩
    refine ⟨.cons hadj' p', ?_, ?_⟩
    · simp [hs]
    · simp [he]

private lemma path_edge_disconnects {n : ℕ} {A : Finset (Sym2 (Fin n))}
    (hA : A.card + CC A = n) {a b : Fin n} (w : (spanningGraph A).Walk a b) (hw : w.IsPath)
    {e : Sym2 (Fin n)} (he : e ∈ w.edges) :
    ¬ CE a b (A.erase e) := by
  induction w with
  | nil => simp at he
  | @cons x y z hadj p ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    have hmem₀ : s(x, y) ∈ A := hadj.1
    have hne₀ : x ≠ y := hadj.2
    have hnotmem_p : s(x, y) ∉ p.edges := fun h =>
      hw.2 (mem_support_of_sym2_mem_edges p h)
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hp
    · intro hxz
      have hyz : CE y z (A.erase s(x, y)) :=
        walk_reachable_subset p fun e' he' =>
          mem_erase.mpr ⟨fun heq => hnotmem_p (heq ▸ he'), walk_edge_mem p he'⟩
      exact forest_erase_not_conn hA hmem₀ (hxz.trans hyz.symm)
    · intro hxz
      have hne_e : s(x, y) ≠ e := fun heq => hnotmem_p (heq ▸ hp)
      have hxy : CE x y (A.erase e) :=
        SimpleGraph.Adj.reachable ⟨mem_erase.mpr ⟨hne_e, hmem₀⟩, hne₀⟩
      exact ih hw.1 hp (hxy.symm.trans hxz)

open Classical in
private lemma filter_eq_path_edges {n : ℕ} {A : Finset (Sym2 (Fin n))}
    (hA : A.card + CC A = n) {a b : Fin n} (w : (spanningGraph A).Walk a b) (hw : w.IsPath) :
    A.filter (fun e => ¬ CE a b (A.erase e)) = w.edges.toFinset := by
  ext e
  simp only [mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨_, hdisc⟩
    by_contra hnot
    exact hdisc (walk_reachable_subset w fun e' he' =>
      mem_erase.mpr ⟨fun heq => hnot (heq ▸ he'), walk_edge_mem w he'⟩)
  · intro he
    exact ⟨walk_edge_mem w he, path_edge_disconnects hA w hw he⟩

end OMA.P_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1.H1 := by
  classical
  intro n R a b hR hab
  dsimp only
  obtain ⟨w₀⟩ := hab
  let w := w₀.toPath
  have hw : w.1.IsPath := w.2
  have hPR : R.filter (fun e => ¬ CE a b (R.erase e)) = w.1.edges.toFinset :=
    OMA.P_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1_H1.filter_eq_path_edges
      hR w.1 hw
  refine ⟨?_, ?_⟩
  · rw [hPR]
    exact OMA.P_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1_H1.walk_reachable_subset
      w.1 fun e he => List.mem_toFinset.mpr he
  · intro T hT hsub
    rw [hPR] at hsub ⊢
    obtain ⟨w', hs, he⟩ :=
      OMA.P_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1_H1.walk_transfer_eq
        w.1 fun e he => hsub (List.mem_toFinset.mpr he)
    have hw' : w'.IsPath := SimpleGraph.Walk.IsPath.mk' (hs.symm ▸ hw.support_nodup)
    rw [OMA.P_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1_H1.filter_eq_path_edges
      hT w' hw', he]
