import OMAReductions.R_g_lz77_linear_pattern_matching_R1

open OMA.S_g_lz77_linear_pattern_matching
open OMA.R_g_lz77_linear_pattern_matching_R1

private lemma drop_eq_cons_of_prefix {u v : List ℕ} {i : ℕ}
    (hpre : u <+: v) (hi : i < u.length) :
    v.drop i = u[i] :: v.drop (i + 1) := by
  obtain ⟨w, rfl⟩ := hpre
  rw [List.drop_append_of_le_length (Nat.le_of_lt hi),
    List.drop_eq_getElem_cons hi, List.cons_append,
    ← List.drop_append_of_le_length hi]

theorem OMA.solution : OMA.R_g_lz77_linear_pattern_matching_R1.H1 := by
  intro t s n hs
  induction n generalizing t s with
  | zero =>
    rw [copyFrom, copyFrom, copyFrom, List.drop_append_of_le_length (le_refl _),
      List.drop_length, List.nil_append, List.drop_eq_getElem_cons hs,
      List.getD_eq_getElem _ _ hs]
    exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩
  | succ n ih =>
    let c := t.getD s 0
    let t' := t ++ [c]
    have hlen : t'.length = t.length + 1 := by simp [t']
    have hs' : s + 1 < t'.length := by omega
    have hlt1 : t.length < t'.length := by omega
    have hlt2 : s < t'.length := by omega
    have hpre1 : t' <+: copyFrom (s + 1) (n + 1) t' :=
      copyPrefix t' (s + 1) (n + 1) 0 (Nat.zero_le _)
    have hpre2 : t' <+: copyFrom (s + 1) n t' :=
      copyPrefix t' (s + 1) n 0 (Nat.zero_le _)
    change (copyFrom (s + 1) (n + 1) t').drop t.length <+: (copyFrom (s + 1) n t').drop s
    rw [drop_eq_cons_of_prefix hpre1 hlt1, drop_eq_cons_of_prefix hpre2 hlt2]
    have hhead : t'[t.length] = t'[s] := by
      simp [t', c, List.getElem_append_left hs, List.getElem?_eq_getElem hs]
    rw [hhead, ← hlen]
    exact List.cons_prefix_cons.mpr ⟨rfl, ih t' (s + 1) hs'⟩
