import OMAReductions.R_sync_aperiodic_strong_n_1_R1
import Mathlib.Data.Fintype.Prod

-- Credit: @Qwert-ly

-- Choose a word fixing the two states with minimal image. Any return
-- from a noncollapsed pair in that image must fix it pointwise.
open Finset OMA.S_sync_aperiodic_strong_n_1 OMA.R_sync_aperiodic_strong_n_1_R1

theorem OMA.solution : OMA.R_sync_aperiodic_strong_n_1_R1.H1 := by
  intro n k δ hn _ haper
  classical
  let C (a b : Fin n) : Finset (Fin n × Fin n) :=
    univ.filter fun (c, d) => ∃ w, act δ w a = c ∧ act δ w b = d
  obtain ⟨⟨p, q⟩, he0, hmin⟩ := exists_min_image
    (univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2) (fun e => (C e.1 e.2).card)
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  have hpq : p ≠ q := (mem_filter.1 he0).2
  have he : (p, q) ∈ C p q := mem_filter.2 ⟨mem_univ _, [], rfl, rfl⟩
  -- Include diagonal pairs so the relation is closed under all words.
  have hR : ∀ a b, (a, b) ∈ C p q → ∀ w,
      (act δ w a, act δ w b) ∈ C p q := by
    intro a b h w
    obtain ⟨u, rfl, rfl⟩ := (mem_filter.1 h).2
    exact mem_filter.2 ⟨mem_univ _, u ++ w, act_append .., act_append ..⟩
  -- Every off-diagonal pair reaches `(p, q)` back: its cone is a subset of `R` at least as large as `R`.
  have hback : ∀ a b, a ≠ b → (a, b) ∈ C p q → ∃ w, act δ w a = p ∧ act δ w b = q := by
    intro a b ne h
    have hit : (p, q) ∈ C a b := eq_of_subset_of_card_le (by
      rintro ⟨c, d⟩ h'
      obtain ⟨w, rfl, rfl⟩ := (mem_filter.1 h').2
      exact hR a b h w)
      (hmin (a, b) (mem_filter.2 ⟨mem_univ _, ne⟩)) ▸ he
    exact (mem_filter.1 hit).2
  -- A word fixing `p` and `q` with an image `S` of minimum size.
  obtain ⟨_, ⟨w0, hp, hq, rfl⟩, hm⟩ := wellFounded_lt.has_min
    {c | ∃ w, act δ w p = p ∧ act δ w q = q ∧ (univ.image (act δ w)).card = c}
    ⟨_, [], rfl, rfl, rfl⟩
  let S := univ.image (act δ w0)
  have hS : ∀ w x, act δ (w ++ w0) x ∈ S := fun w x =>
    mem_image.2 ⟨_, mem_univ _, (act_append ..).symm⟩
  have hid : ∀ u v, act δ (w0 ++ u ++ w0 ++ v) p = p → act δ (w0 ++ u ++ w0 ++ v) q = q →
      ∀ x ∈ S, act δ (u ++ w0) x = x := by
    intro u v h1 h2 x hx
    obtain ⟨s, hs⟩ := haper (u ++ w0)
    have : Set.InjOn (act δ (u ++ w0)) S := by
      rw [← card_image_iff]
      refine le_antisymm card_image_le ((not_lt.1 (hm _ ⟨_, h1, h2, rfl⟩)).trans ?_)
      rw [show act δ (w0 ++ u ++ w0 ++ v) = act δ v ∘ act δ (u ++ w0) ∘ act δ w0 from
        funext fun _ => by simp [act_append], ← image_image, ← image_image]
      exact card_image_le
    exact this.iterate (fun y _ => hS u y) s (hS u x) hx (iterate_absorb hs x)
  -- Apply the rank argument directly to the word reaching the edge
  -- followed by w. This avoids proving a separate retraction lemma.
  have fixed (a b) (h : (a, b) ∈ C p q) (w)
      (ne : act δ (w ++ w0) a ≠ act δ (w ++ w0) b) : act δ (w ++ w0) a = p := by
    obtain ⟨v, hv, hv'⟩ := hback _ _ ne (hR a b h _)
    obtain ⟨u, rfl, rfl⟩ := (mem_filter.1 h).2
    have := hid (u ++ w) v (by simpa [act_append, hp] using hv)
      (by simpa [act_append, hq] using hv') p (hp ▸ hS [] p)
    simpa [act_append] using this
  refine ⟨Relation.ReflTransGen fun x y => (x, y) ∈ C p q, fun _ => .refl,
    fun x y hxy hyx => ?_, fun _ _ _ => .trans,
    fun x y a h => h.rec .refl fun {b c} _ h ih =>
      ih.tail (hR b c h [a]),
    p, q, hpq, .single he⟩
  induction hxy with
  | refl => rfl
  | @tail z y hxz hzy ih =>
    by_cases ne : z = y
    · subst y; exact ih hyx
    obtain ⟨w, hwx, hwz⟩ := hback _ _ ne hzy
    have : act δ (w ++ w0) z = q := (hyx.trans hxz).rec (by rw [act_append, hwz, hq])
      fun _ h ih => of_not_not fun hne => hpq ((fixed _ _ h w (fun e => hne (e ▸ ih))).symm.trans ih)
    simp [act_append, hwx, hp, hpq] at this
