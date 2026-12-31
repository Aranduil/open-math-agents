import OMAStatements.S_mo_263535_c2

open OMA.S_mo_263535_c2

private theorem mo_order {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∀ v, G.degree v = 3) : Even n ∧ (0 < n → 4 ≤ n) := by
  constructor
  · have h3 : Odd (3 : ℕ) := by exact ⟨1, rfl⟩
    simpa [h, h3] using G.even_card_odd_degree_vertices
  · intro hn
    have hv := G.degree_lt_card_verts (⟨0, hn⟩ : Fin n)
    rw [h, Fintype.card_fin] at hv
    omega

private theorem mo_bound {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (h : IsCubicConnectedDiamLe n D G) : n + 2 ≤ 3 * 2 ^ D := by
  classical
  let r : Fin n := ⟨0, hn⟩
  let S (i : ℕ) := Finset.univ.filter fun v => G.dist r v = i
  let B (i : ℕ) := Finset.univ.filter fun v => G.dist r v ≤ i
  have pred (v : Fin n) (i : ℕ) (hv : v ∈ S (i+1)) :
      ∃ u ∈ S i, G.Adj u v := by
    have hd : G.dist r v = i + 1 := by simpa [S] using hv
    obtain ⟨p, hp⟩ := h.2.1.exists_walk_length_eq_dist r v
    have hn : ¬p.Nil := by
      intro hnil
      have hz : p.length = 0 := by simpa using hnil
      omega
    have ha := p.adj_penultimate hn
    refine ⟨p.penultimate, ?_, ha⟩
    have hl := G.dist_le p.dropLast
    rw [p.length_dropLast] at hl
    have ht : G.dist r v ≤ G.dist r p.penultimate + G.dist p.penultimate v :=
      h.2.1.dist_triangle
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at ht
    have he : G.dist r p.penultimate = i := by omega
    simp [S, he]
  have layer (i : ℕ) : (S (i+2)).card ≤ 2 * (S (i+1)).card := by
    have sub : S (i+2) ⊆ (S (i+1)).biUnion
        (fun u => (G.neighborFinset u).filter fun v => v ∈ S (i+2)) := by
      intro v hv
      obtain ⟨u, hu, ha⟩ := pred v (i+1) hv
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨by simpa using ha, hv⟩⟩
    refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
    rw [mul_comm]
    calc
      _ ≤ ∑ _u ∈ S (i+1), 2 := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨w, hw, ha⟩ := pred u i hu
        have hw' : w ∉ S (i+2) := by simp [S] at hw ⊢; omega
        have hm : w ∈ G.neighborFinset u := by simpa using ha.symm
        have hs : (G.neighborFinset u).filter (fun v => v ∈ S (i+2)) ⊆
            (G.neighborFinset u).erase w := by
          intro v hv
          obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_erase.mpr ⟨fun e => hw' (e ▸ hv'), hv⟩
        exact (Finset.card_le_card hs).trans (by simp [Finset.card_erase_of_mem hm, h.1])
      _ = _ := by simp
  have zero : B 0 = {r} := by
    ext v
    simp [B, h.2.1.dist_eq_zero_iff, eq_comm]
  have one : (S 1).card ≤ 3 := by
    exact (Finset.card_le_card (show S 1 ⊆ G.neighborFinset r from by
      intro v hv
      simpa [S, SimpleGraph.dist_eq_one_iff_adj] using hv)).trans (by simp [h.1])
  have bounds (i : ℕ) : (S (i+1)).card ≤ 3 * 2 ^ i := by
    induction i with
    | zero => simpa using one
    | succ i ih =>
      calc
        _ ≤ 2 * (S (i+1)).card := layer i
        _ ≤ 2 * (3 * 2 ^ i) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ac_rfl
  have step (i : ℕ) : (B (i+1)).card ≤ (B i).card + (S (i+1)).card := by
    have eq : B (i+1) = B i ∪ S (i+1) := by
      ext v
      simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [eq]
    exact Finset.card_union_le _ _
  have total (i : ℕ) : (B i).card + 2 ≤ 3 * 2 ^ i := by
    induction i with
    | zero => simp [zero]
    | succ i ih =>
      have hs := step i
      have hl := bounds i
      rw [pow_succ]
      omega
  have full : B D = Finset.univ := by
    ext v
    simp [B, h.2.2 r v]
  simpa [full] using total D

private def mo_graph (n : ℕ) (f : Fin n → Fin n → Bool)
    (hs : ∀ u v, f u v = f v u) (hl : ∀ u, f u u = false) : SimpleGraph (Fin n) where
  Adj u v := f u v = true
  symm := ⟨fun u v h => (hs v u).trans h⟩
  loopless := ⟨fun u => by simp [hl]⟩

private theorem mo_example {n D : ℕ} [Nonempty (Fin n)] (f : Fin n → Fin n → Bool)
    (hs : ∀ u v, f u v = f v u) (hl : ∀ u, f u u = false)
    (hd : ∀ u, (Finset.univ.filter fun v => f u v = true).card = 3)
    (hp : ∀ u v, u = v ∨ (f u v = true ∧ 1 ≤ D) ∨
      ((∃ w, f u w = true ∧ f w v = true) ∧ 2 ≤ D)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), IsCubicConnectedDiamLe n D G := by
  let G := mo_graph n f hs hl
  letI : DecidableRel G.Adj := by
    dsimp [G, mo_graph]
    infer_instance
  refine ⟨G, inferInstance, ?_, ?_, ?_⟩
  · intro u
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    exact hd u
  · refine ⟨fun u v => ?_⟩
    rcases hp u v with e | ⟨ha, _⟩ | ⟨⟨w, hw, hv⟩, _⟩
    · subst v; exact ⟨SimpleGraph.Walk.nil⟩
    · exact SimpleGraph.Adj.reachable ha
    · exact (SimpleGraph.Adj.reachable (G := G) hw).trans (SimpleGraph.Adj.reachable hv)
  · intro u v
    rcases hp u v with e | ⟨ha, hd⟩ | ⟨⟨w, hw, hv⟩, hd⟩
    · subst v; simp
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr (show G.Adj u v from ha)).le.trans hd
    · have huw : G.Adj u w := hw
      have hwv : G.Adj w v := hv
      have ht := hwv.reachable.dist_triangle_right u
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr huw,
        SimpleGraph.dist_eq_one_iff_adj.mpr hwv] at ht
      omega

theorem OMA.solution : type_of% @OMA.S_mo_263535_c2.main := by
  refine ⟨fun n G _ => mo_order G, fun n D G _ hn _ => mo_bound G hn, ?_, ?_, ?_⟩
  · exact mo_example (n := 4) (D := 1) (fun u v => decide (u ≠ v))
      (by decide) (by decide) (by decide) (by decide)
  · intro n hn
    have hn' : n = 6 ∨ n = 8 ∨ n = 10 := by simpa using hn
    have hn0 : 0 < n := by omega
    refine ⟨?_, fun G _ h => ?_⟩
    · rcases hn' with rfl | rfl | rfl
      · exact mo_example (n := 6) (D := 2) (fun u v => decide ((u.val < 3) ≠ (v.val < 3)))
          (by decide) (by decide) (by decide) (by decide)
      · exact mo_example (n := 8) (D := 2)
          (fun u v => decide ((u.val + 1) % 8 = v.val ∨ (v.val + 1) % 8 = u.val ∨
            (u.val + 4) % 8 = v.val))
          (by decide) (by decide) (by decide) (by decide)
      · exact mo_example (n := 10) (D := 2)
          (fun u v => decide ((u.val % 5 = v.val % 5 ∧ u ≠ v) ∨
            (u.val / 5 = v.val / 5 ∧
              ((u.val + (u.val / 5 + 1)) % 5 = v.val % 5 ∨
               (v.val + (v.val / 5 + 1)) % 5 = u.val % 5))))
          (by decide) (by decide) (by decide) (by decide)
    · have hb := mo_bound G hn0 h
      norm_num at hb
      omega
  · intro n G _ hn hd hc
    by_contra! h
    have hb := mo_bound (D := 2) G (by omega) ⟨hd, hc, fun u v => by have := h u v; omega⟩
    norm_num at hb
    omega
