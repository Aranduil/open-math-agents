import OMAStatements.S_mo_162186

open OMA.S_mo_162186 RegularExpression
open Language

lemma cl : ∀ {n} (c : Fin n → Bool), regexNodes (clauseRegex c) ≤ 4 * n + 1 ∧
    ∀ w, w ∈ (clauseRegex c).matches' ↔ ∃ a, w = .ofFn a ∧ ∀ i, c i → a i
  | 0, _ => by simp [clauseRegex]; decide
  | n+1, c => by
    have e (a w) : a ∈ ({w} : Language Bool) ↔ a = w := .rfl
    have := cl (c ·.succ)
    cases d : c 0 <;> simp [clauseRegex, symbolRegex, regexNodes, d, ← plus_def, ← comp_def, this, mem_mul, mem_add, Fin.exists_fin_succ_pi, Fin.forall_fin_succ, List.ofFn_succ, e]
    <;> grind

theorem OMA.solution : type_of% @OMA.S_mo_162186.main := λ n l ↦ by
  induction l with
  | nil => simp [dnfRegex]; decide
  | cons c l h =>
    have := cl c
    simp [dnfRegex, regexNodes, ← plus_def, this, mem_add, ExistsUnique] at h ⊢
    grind [List.ofFn_inj]
