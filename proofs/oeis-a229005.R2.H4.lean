import OMAReductions.R_oeis_a229005_R2

/-!
Chvátal and Erdős, A note on Hamiltonian circuits, Theorem 1 (1972).
We use the successors on a longest circuit of all neighbors of an exterior component.
Reduction and two-coloring formulation by @thatoneguy006.
https://www.renyi.hu/~p_erdos/1972-02.pdf
-/

open List Finset in
theorem OMA.solution : OMA.R_oeis_a229005_R2.H4 := by
  intro n hn E irr sym cond
  obtain ⟨x, y, e⟩ : ∃ x y, E x y := by
    by_contra no
    have := cond univ ∅ (fun x _ y _ h => no ⟨x, y, h⟩) (by simp) (· == 0)
      (fun x _ y _ h => (no ⟨x, y, h⟩).elim) 0 (by simp) (Fin.last n) (by simp)
    simp [Fin.ext_iff] at this
    omega
  let L := {l : List (Fin (n+1)) | l.Nodup ∧ Cycle.Chain E l}
  have two : [x, y] ∈ L := by
    simp [L, e, sym _ _ e, show x ≠ y from fun h => irr x (h ▸ e)]
  obtain ⟨l, ⟨nd, ch⟩, max⟩ := Set.exists_max_image L length
    ((finite_length_le _ (n+1)).subset fun l h => by simpa using h.1.length_le_card) ⟨_, two⟩
  have chain (p : List _) (r : l ~r p) : p.IsChain E := by
    have h := Cycle.coe_eq_coe.2 r ▸ ch
    cases p
    · exact .nil
    exact ((Cycle.chain_coe_cons ..).1 h).left_of_append
  have all (z) : z ∈ l := by
    classical
    by_contra hz
    let H : SimpleGraph (Fin (n+1)) := ⟨fun a b => E a b ∧ a ∉ l ∧ b ∉ l,
      ⟨fun _ _ h => ⟨sym _ _ h.1, h.2.symm⟩⟩, ⟨fun a h => irr a h.1⟩⟩
    have out (w) (h : H.Reachable z w) : w ∉ l := by
      rw [H.reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact hz
      | tail _ h => exact h.2.2
    let P a := ∃ u, H.Reachable z u ∧ E u a
    have splice (p : List _) (r : l ~ p) (c : p.IsChain E) (x y) (hx : p.head? = some x)
        (hy : p.getLast? = some y) (pu : P x) (pv : P y) : False := by
      obtain ⟨u, hu, eu⟩ := pu
      obtain ⟨v, hv, ev⟩ := pv
      obtain ⟨q, hq⟩ := (hv.symm.trans hu).exists_isPath
      obtain ⟨p, rfl⟩ := head?_eq_some_iff.1 hx
      have h := max (x :: p ++ q.support) ⟨(r.nodup_iff.1 nd).append hq.support_nodup fun w hw k =>
          out w (hv.trans (q.takeUntil w k).reachable) (r.mem_iff.2 hw),
        (Cycle.chain_coe_cons ..).2 ((c.append (q.isChain_adj_support.imp fun _ _ h => h.1) ?_).append
          (.singleton x) ?_)⟩
      · simp [r.length_eq] at h
      · rw [hy, head?_eq_some_head q.support_ne_nil, q.head_support]
        rintro _ ⟨⟩ _ ⟨⟩
        exact sym _ _ ev
      · rw [getLast?_append_of_ne_nil _ q.support_ne_nil, getLast?_eq_some_getLast q.support_ne_nil,
          q.getLast_support]
        rintro _ ⟨⟩ _ ⟨⟩
        exact eu
    have next (m : List _) (a) (r : l ~r m ++ [a]) : (m ++ [a]).head? = some (l.formPerm a) := by
      cases m <;> simp [formPerm_eq_of_isRotated nd r]
    have turn (a) (ha : a ∈ l) : ∃ m, l ~r m ++ [a] := by
      obtain ⟨s, t, rfl⟩ := append_of_mem ha
      exact ⟨t ++ s, by simpa using isRotated_append (l := s ++ [a]) (l' := t)⟩
    have avoid (a) (ha : a ∈ l) (pa : P a) : ¬ P (l.formPerm a) := fun pb => by
      obtain ⟨m, r⟩ := turn a ha
      exact splice _ r.perm (chain _ r) _ a (next m a r) (by simp) pb pa
    have noChord (a c) (ha : a ∈ l) (hc : c ∈ l) (pa : P a) (pc : P c) (ne : a ≠ c)
        (e : E (l.formPerm a) (l.formPerm c)) : False := by
      obtain ⟨m, r⟩ := turn a ha
      obtain ⟨s, t, rfl⟩ := append_of_mem (show c ∈ m by simpa [ne.symm] using r.mem_iff.1 hc)
      have r1 : l ~r (s ++ [c]) ++ (t ++ [a]) := by simpa using r
      have ch1 := chain _ r1
      have fa := next _ _ r
      have fc := next (t ++ [a] ++ s) c (by simpa using r1.trans isRotated_append)
      refine splice ((s ++ [c]).reverse ++ (t ++ [a]))
        (r1.perm.trans ((reverse_perm _).symm.append_right _))
        ((isChain_reverse.2 (ch1.left_of_append.imp fun a b => sym a b)).append ch1.right_of_append ?_)
        c a (by simp) (by simp [getLast?_cons]) pc pa
      rw [getLast?_reverse]
      intro x hx y hy
      obtain rfl : x = l.formPerm a := by cases s <;> simp_all
      obtain rfl : y = l.formPerm c := by cases t <;> simp_all
      exact e
    obtain ⟨b, hb⟩ := exists_mem_of_length_pos (Nat.two_pos.trans_le (max _ two))
    obtain ⟨a, ha, pa⟩ : ∃ a ∈ l, ¬ P a := by
      by_cases h : P b
      · exact ⟨_, formPerm_apply_mem_of_mem hb, avoid b hb h⟩
      exact ⟨b, hb, h⟩
    let D := l.toFinset.filter P
    have zf (a) (ha : a ∈ l) (pa : P a) (k : E z (l.formPerm a)) : False := avoid a ha pa ⟨z, .refl _, k⟩
    have := cond (insert z (D.image l.formPerm)) D ?_ ?_ (fun v => decide (H.Reachable z v))
      (fun u hu v hv h => ?_) z (by simp [D, hz]) a (by simp [D, pa])
    · exact out a ((decide_eq_decide.1 this).1 (.refl _)) ha
    · intro u hu v hv h
      simp only [mem_insert, mem_image, D, Finset.mem_filter, mem_toFinset] at hu hv
      rcases hu with rfl | ⟨a, ⟨ha, pa⟩, rfl⟩ <;> rcases hv with rfl | ⟨c, ⟨hc, pc⟩, rfl⟩
      · exact irr _ h
      · exact zf c hc pc h
      · exact zf a ha pa (sym _ _ h)
      · exact noChord a c ha hc pa pc (fun k => irr _ (k ▸ h)) h
    · rw [card_insert_of_notMem, card_image_of_injective _ l.formPerm.injective]
      · exact Nat.lt_succ_self _
      simp [D]
      exact fun a ha _ k => hz (k ▸ formPerm_apply_mem_of_mem ha)
    · have survive (u v) (hu : H.Reachable z u) (hv : v ∉ D) (h : E u v) : H.Reachable z v :=
        hu.trans (SimpleGraph.Adj.reachable
          ⟨h, out u hu, fun k => hv (Finset.mem_filter.2 ⟨mem_toFinset.2 k, u, hu, h⟩)⟩)
      exact decide_eq_decide.2 ⟨fun k => survive u v k hv h, fun k => survive v u k hu (sym _ _ h)⟩
  let g := nd.getEquivOfForallMemList l all
  have len : l.length = n+1 := by simpa using Fintype.card_congr g
  refine ⟨(finCongr len.symm).trans g, fun i => ?_⟩
  have := (chain _ ⟨i, rfl⟩).getElem 0 (by simp; omega)
  simpa [g, getElem_rotate, Fin.val_add, len, add_comm, Nat.mod_eq_of_lt i.isLt] using this
