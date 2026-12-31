import OMAReductions.R_srs_aaa_babb_R2_H1_R1

-- Credit: @GusEllerm

section

open OMA.S_srs_aaa_babb Relation

-- Scan from the left, holding back the current run of zeros modulo three.
private def go (k : Fin 3) : Word → Word
  | [] => List.replicate k 0 ++ []
  | 0 :: w => go (k + 1) w
  | 1 :: w => List.replicate k 0 ++ 1 :: go 0 w

private lemma len : ∀ w k, (go k w).length ≤ 3 * w.count 1 + 2
  | [], k => by simpa [go] using k.is_le
  | 0 :: w, k => len w (k + 1)
  | 1 :: w, k => by
    have := len w 0
    have := k.isLt
    simp [go]
    omega

private lemma pre (p : Word) {x y : Word} (h : ReflTransGen Step x y) :
    ReflTransGen Step (p ++ 1 :: x) (p ++ 1 :: y) :=
  h.lift (p ++ 1 :: ·) fun _ _ ⟨u, v, l, r, m, a, b⟩ => ⟨p ++ 1 :: u, v, l, r, m, by simp [a], by simp [b]⟩

private lemma z (t : Word) : ∀ k : Fin 3,
    ReflTransGen Step (List.replicate (k + 1 : ℕ) 0 ++ t) (List.replicate (k + 1 : Fin 3) 0 ++ t)
  | 0 | 1 => .refl
  | 2 => .single ⟨[], t, _, _, .head _, rfl, rfl⟩

private lemma cz : ∀ w k, ReflTransGen Step (0 :: go k w) (go (k + 1) w)
  | [], k => z [] k
  | 0 :: w, k => cz w (k + 1)
  | 1 :: _, k => z _ k

private lemma r1 (v : Word) : ∀ u k, go k (u ++ [0, 0, 0] ++ v) = go k (u ++ v)
  | [], 0 | [], 1 | [], 2 => rfl
  | 0 :: u, k => r1 v u (k + 1)
  | 1 :: u, k => congrArg (List.replicate k 0 ++ 1 :: ·) (r1 v u 0)

private lemma r2 (v : Word) : ∀ u k,
    ReflTransGen Step (go k (u ++ [1, 0, 1, 1] ++ v)) (go k (u ++ [0, 1, 1, 1, 0] ++ v))
  | [], k => .head ⟨List.replicate k 0, go 0 v, _, _, .tail _ (.head _), by simp [go],
      by simp [List.replicate_succ']⟩ ((z _ k).trans (pre _ (pre [] (pre [] (cz v 0)))))
  | 0 :: u, k => r2 v u (k + 1)
  | 1 :: u, k => pre _ (r2 v u 0)

theorem OMA.solution : OMA.R_srs_aaa_babb_R2_H1_R1.H2 :=
  ⟨go 0, (len · 0), fun _ => rfl, (cz · 0), fun _ _ ⟨u, v, _, _, m, a, b⟩ => by
    subst a b
    rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
    · rw [r1, List.append_nil]
    · exact r2 v u 0⟩

end
