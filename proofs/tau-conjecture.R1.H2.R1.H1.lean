import OMAReductions.R_tau_conjecture_R1_H2_R1

-- Credit: @ordinarybob

section

open Polynomial OMA.S_tau_conjecture

private def Reach (n : ℕ) (v : List ℤ[X]) : Prop :=
  ∃ q, Valid q ∧ (∀ a ∈ q, a.op ≠ .sub) ∧ q.length ≤ n ∧ v ⊆ run q

private lemma run_snoc (q : List Instr) (a : Instr) : run (q ++ [a]) = run q ++ [a.eval (run q)] := by
  simp [run]

private lemma run_length (q : List Instr) : (run q).length = q.length + 2 := by
  induction q using List.reverseRecOn <;> simp_all [run]

private lemma grow {n v} (h : Reach n v) (o : Op) (a b : ℤ[X])
    (ha : a ∈ v := by simp [*, Instr.eval]) (hb : b ∈ v := by simp [*, Instr.eval])
    (ho : o ≠ .sub := by decide) : Reach (n + 1) (Instr.eval [a, b] ⟨o, 0, 1⟩ :: v) := by
  obtain ⟨q, hv, hm, l, s⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (s ha)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (s hb)
  refine ⟨q ++ [⟨o, i, j⟩], fun k hk => ?_, by simpa [or_imp, forall_and] using ⟨hm, ho⟩,
    by simpa, ?_⟩
  · rcases Nat.lt_or_ge k q.length with h | h
    · simpa [List.getElem_append_left h] using hv k h
    · obtain rfl : k = q.length := by simp at hk; omega
      rw [run_length] at hi hj
      simp [hi, hj]
  · rw [run_snoc, List.cons_subset]
    exact ⟨by cases o <;> simp [Instr.eval, hi, hj], List.subset_append_of_subset_left _ s⟩

theorem OMA.solution : OMA.R_tau_conjecture_R1_H2_R1.H1 := by
  intro p hp flip
  suffices ∃ n v, Reach n v ∧ n ≤ 6 * p.length + 2 ∧ ∀ f ∈ run p, ∃ g ∈ v, ∃ h ∈ v,
      ∀ x : ℤ, eval x g - eval x h = eval (if flip then -x else x) f by
    obtain ⟨n, v, ⟨q, hv, hm, l, s⟩, l', w⟩ := this
    refine ⟨q, hv, hm, l.trans l', fun f hf => ?_⟩
    obtain ⟨g, hg, h, hh, e⟩ := w f hf
    exact ⟨g, s hg, h, s hh, e⟩
  induction p using List.reverseRecOn with
  | nil =>
    have h : Reach 0 [1, X] := ⟨[], by simp [Valid], by simp, le_rfl, by simp [run]⟩
    refine ⟨_, _, grow (grow h .add 1 1) .add X 1, le_rfl, fun f hf => ?_⟩
    obtain rfl | rfl : f = 1 ∨ f = X := by simpa [run] using hf
    · exact ⟨1 + 1, by simp [Instr.eval], 1, by simp, by simp⟩
    · cases flip
      · exact ⟨X + 1, by simp [Instr.eval], 1, by simp, by simp⟩
      · exact ⟨1, by simp, X + 1, by simp [Instr.eval], by simp⟩
  | append_singleton p ins ih =>
    obtain ⟨n, v, hq, l, w⟩ := ih fun k hk => by
      have := hp k (by simp; omega)
      rwa [List.getElem_append_left hk] at this
    have idx : ins.i < p.length + 2 ∧ ins.j < p.length + 2 := by simpa using hp p.length (by simp)
    have mem : ∀ k < p.length + 2, (run p).getD k 0 ∈ run p := fun k hk => by
      simp [List.getD, run_length, hk]
    obtain ⟨a, ha, b, hb, e⟩ := w _ (mem _ idx.1)
    obtain ⟨c, hc, d, hd, e'⟩ := w _ (mem _ idx.2)
    suffices ∃ m u, Reach m u ∧ m ≤ n + 6 ∧ v ⊆ u ∧ ∃ g ∈ u, ∃ h ∈ u,
        ∀ x : ℤ, eval x g - eval x h = eval (if flip then -x else x) (ins.eval (run p)) by
      obtain ⟨m, u, hu, l', s, key⟩ := this
      refine ⟨m, u, hu, by simp; omega, fun f hf => ?_⟩
      rw [run_snoc, List.mem_append, List.mem_singleton] at hf
      obtain hf | rfl := hf
      · obtain ⟨g, hg, h, hh, eq⟩ := w f hf
        exact ⟨g, s hg, h, s hh, eq⟩
      · exact key
    cases hop : ins.op with
    | add =>
      exact ⟨_, _, grow (grow hq .add a c) .add b d, by omega, fun _ h => by simp [h],
        a + c, by simp [Instr.eval], b + d, by simp [Instr.eval], fun x => by
          simp only [Instr.eval, hop, eval_add, ← e, ← e']; ring⟩
    | sub =>
      exact ⟨_, _, grow (grow hq .add a d) .add b c, by omega, fun _ h => by simp [h],
        a + d, by simp [Instr.eval], b + c, by simp [Instr.eval], fun x => by
          simp only [Instr.eval, hop, eval_add, eval_sub, ← e, ← e']; ring⟩
    | mul =>
      exact ⟨_, _, grow (grow (grow (grow (grow (grow hq .mul a c) .mul b d) .add (a * c) (b * d))
          .mul a d) .mul b c) .add (a * d) (b * c), by omega, fun _ h => by simp [h],
        a * c + b * d, by simp [Instr.eval], a * d + b * c, by simp [Instr.eval], fun x => by
          simp only [Instr.eval, hop, eval_add, eval_mul, ← e, ← e']; ring⟩

end
