import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1

-- Step opg-hamiltonian-cycles-in-line-graphs.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction opg-hamiltonian-cycles-in-line-graphs.R2.H1.R1.H1.R1
-- Credit: @CainMinami
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L19-L21 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L23-L29 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L31-L34 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L36-L70 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L72-L110 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L112-L116 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L118-L134 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L136-L164 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L166-L178 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L180-L198 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L200-L204 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L206-L226 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L228-L253 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L255-L280 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L282-L347 (via LTS Wiki)

namespace OMA.P_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1_H2

open SimpleGraph Walk

/-- In a longest cycle `w`, take two darts whose heads both have neighbours in the same exterior
component (the one reached from `x`). Their tails are not adjacent: otherwise there is a longer cycle. -/
lemma chord {V : Type} {G : SimpleGraph V} {v x : V} {w : G.Walk v v} (hc : w.IsCycle)
    (hmax : ∀ z (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
    {d e : G.Dart} (hd : d ∈ w.darts) (he : e ∈ w.darts) (hne : e ≠ d)
    (ha : ∃ y, G.Adj d.snd y ∧ ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∉ w.support)
    (hb : ∃ y, G.Adj e.snd y ∧ ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∉ w.support)
    (h : G.Adj d.fst e.fst) : False := by
  classical
  obtain ⟨y, hay, p₁, hp₁⟩ := ha
  obtain ⟨z, hbz, p₂, hp₂⟩ := hb
  -- open the cycle at `d`, then split the remaining path at `e`
  obtain ⟨p₀, q₀, hw⟩ := (isSubwalk_toWalk_adj_iff_mem_darts w).mpr hd
  have he' : e ∈ (q₀.append p₀).darts := by
    simp [hw] at he ⊢
    tauto
  obtain ⟨p, q, hr⟩ := (isSubwalk_toWalk_adj_iff_mem_darts _).mpr he'
  have ht : w.support.tail = p₀.support.tail ++ q₀.support := by
    rw [hw, ← append_assoc, support_append, List.tail_append_of_ne_nil p₀.support_ne_nil]
    rfl
  have hn : (q₀.append p₀).support.Nodup := by
    rw [support_append, List.nodup_append_comm, ← ht]
    exact hc.support_nodup
  have hsub : (q₀.append p₀).support ⊆ w.support := fun t => by
    simp [hw, mem_support_append_iff]
    tauto
  rw [hr, ← append_assoc, support_append] at hn hsub
  have hs : ∀ t ∈ (p₁.reverse.append p₂).bypass.support, t ∉ w.support := fun t ht => by
    have := support_bypass_subset_support _ ht
    rw [mem_support_append_iff, support_reverse, List.mem_reverse] at this
    exact this.elim (hp₁ t) (hp₂ t)
  have := hmax _ (cons hay ((p₁.reverse.append p₂).bypass.append
      (cons hbz.symm (q.append (cons h p.reverse))))) <|
    isCycle_iff_isPath_tail_and_le_length.mpr <| by
      refine ⟨?_, by simp; omega⟩
      simp [isPath_def, support_append]
      refine List.nodup_append'.mpr ⟨(bypass_isPath _).support_nodup,
        (((List.reverse_perm _).append_left _).trans List.perm_append_comm).nodup_iff.mpr hn,
        fun t ht h => hs t ht (hsub ?_)⟩
      exact List.mem_append.mpr (by simpa [or_comm] using h)
  have := congrArg length hw
  have := congrArg length hr
  simp [Adj.toWalk] at *
  omega

end OMA.P_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1_H2

open SimpleGraph Walk in
theorem OMA.solution : OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1.H2 := by
  classical
  intro V _ _ G hconn v C hC h4 hClt
  by_cases hExt : ∃ (y : V) (D : G.Walk y y), D.IsCycle ∧ C.length < D.length
  · obtain ⟨y, D, hD, hlt⟩ := hExt
    exact .inl ⟨y, D, hD, hlt, by simpa using hD.support_nodup.length_le_card⟩
  have hmax : ∀ z (u : G.Walk z z), u.IsCycle → u.length ≤ C.length :=
    fun z u hu => not_lt.mp fun hlt => hExt ⟨z, u, hu, hlt⟩
  have hm : ∀ a ∈ C.support, a ∈ C.support.tail := fun a h =>
    (C.mem_support_iff.mp h).elim (· ▸ C.end_mem_tail_support hC.not_nil) id
  obtain ⟨x, hx⟩ : ∃ x, x ∉ C.support := by
    by_contra! h
    have := (Finset.univ.nodup_toList.subperm (l₂ := C.support.tail) fun a _ => hm a (h a)).length_le
    simp at this
    omega
  -- vertices of `C` with a neighbour in the exterior component of `x`
  let A := C.support.tail.toFinset.filter fun a =>
    ∃ y, G.Adj a y ∧ ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∉ C.support
  have hA : 4 ≤ A.card := by
    by_contra! hlt
    obtain ⟨a, ha, hna⟩ : ∃ a ∈ C.support.tail, a ∉ A := by
      by_contra! h
      have := (hC.support_nodup.subperm (l₂ := A.toList) fun a ha => by simpa using h a ha).length_le
      simp at this
      omega
    obtain ⟨t⟩ := (hconn.2 A hlt).preconnected
      ⟨x, fun h => hx (List.mem_of_mem_tail (by simp [A] at h; exact h.1))⟩ ⟨a, hna⟩
    obtain ⟨d, -, ⟨p, hp⟩, hn⟩ := t.exists_boundary_dart
      {y | ∃ p : G.Walk x y.1, ∀ z ∈ p.support, z ∉ C.support} ⟨nil, by simpa⟩
      fun ⟨p, hp⟩ => hp _ p.end_mem_support (List.mem_of_mem_tail ha)
    refine hn ⟨p.concat (induce_adj.mp d.adj), ?_⟩
    simp [support_concat, or_imp, forall_and]
    exact ⟨hp, fun h => d.snd.2 (by simpa [A, hm _ h] using ⟨_, d.adj.symm, p, hp⟩)⟩
  -- their predecessors on `C` are independent
  let E := C.darts.toFinset.filter fun d => d.snd ∈ A
  refine .inr ⟨E.image (·.fst), hA.trans ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · refine (Finset.card_le_card fun a ha => ?_).trans (Finset.card_image_le (f := (·.snd)) (s := E))
      have h : a ∈ C.support.tail := by
        simp [A] at ha
        exact ha.1
      rw [← C.map_snd_darts, List.mem_map] at h
      obtain ⟨d, hd, rfl⟩ := h
      exact Finset.mem_image_of_mem _ (by simp [E, hd, ha])
    · intro d hd e he h
      simp [E] at hd he
      exact List.inj_on_of_nodup_map (C.map_fst_darts ▸ hC.nodup_dropLast_support) hd.1 he.1 h
  · simp only [Finset.forall_mem_image]
    intro d hd e he h
    simp [E, A] at hd he
    obtain rfl | hne := eq_or_ne e d
    · exact G.irrefl h
    exact OMA.P_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1_H2.chord
      hC hmax hd.1 he.1 hne hd.2.2 he.2.2 h
