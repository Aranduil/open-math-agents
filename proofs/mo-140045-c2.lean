import OMAStatements.S_mo_140045_c2
import Mathlib

-- Credit: @pankajarm (original proof) and @cenyejinxi (shortening in #418994)
-- Source: https://mathoverflow.net/questions/140045
-- Retain the corrected statement, search bound, and looping example.

namespace OMA.P_mo_140045_c2

open OMA.S_mo_140045_c2 List

lemma self_mem_parts (t : T) : t ∈ parts t := by
  cases t <;> simp [parts]

lemma parts_trans {t y : T} (h : y ∈ parts t) : parts y ⊆ parts t := by
  induction t with
  | base i => simp_all [parts]
  | fn a b iha ihb =>
    simp [parts] at h
    rcases h with rfl | h | h
    · rfl
    · exact fun z hz => by simp [parts, iha h hz]
    · exact fun z hz => by simp [parts, ihb h hz]

lemma mem_choices (x r : T) (l : List T) : (l, r) ∈ choices x ↔ l.foldr .fn r = x := by
  induction x generalizing l <;> cases l <;> simp [choices, *, and_comm, eq_comm]

lemma args_parts (r : T) (l : List T) : ∀ a ∈ l, a ∈ parts (l.foldr .fn r) := by
  induction l <;> simp_all [parts, self_mem_parts]

lemma spine {g r} : ∀ l : List T, Derives g (l.foldr .fn r) → (∀ a ∈ l, Derives g a) → Derives g r
  | [], h, _ => h
  | a :: l, h, ha => spine l (h.app (ha a mem_cons_self)) fun b hb => ha b (mem_cons_of_mem _ hb)

lemma search_succ (k : Nat) (g : List T) (t : T) :
    search (k+1) g t = true ↔
      (∃ a b, t = T.fn a b ∧ search k (a :: g) b = true) ∨
      ∃ l : List T, l.foldr .fn t ∈ g ∧ ∀ a ∈ l, search k g a = true := by
  cases t <;> simp [search, mem_choices]

lemma search_mono : ∀ {k k' g g' t}, k ≤ k' → g ⊆ g' → search k g t = true → search k' g' t = true
  | 0, _, _, _, _, _, _, h => by simp [search] at h
  | k+1, k'+1, g, g', t, hk, hg, h => by
    rw [search_succ] at h ⊢
    have hk := Nat.le_of_succ_le_succ hk
    exact h.imp (fun ⟨a, b, e, h⟩ => ⟨a, b, e, search_mono hk (cons_subset_cons _ hg) h⟩)
      fun ⟨l, hl, h⟩ => ⟨l, hg hl, fun a ha => search_mono hk hg (h a ha)⟩

def R : List T → T → Prop
  | g, .base i => ∃ k, search k g (.base i) = true
  | g, .fn a b => ∀ g', g ⊆ g' → R g' a → R g' b

lemma R_mono : ∀ t {g g'}, g ⊆ g' → R g t → R g' t
  | .base _, _, _, hs, ⟨k, h⟩ => ⟨k, search_mono le_rfl hs h⟩
  | .fn _ _, _, _, hs, h => fun u i => h u (fun _ x => i (hs x))

lemma sameCtx {g : List T} : g ⊆ g := fun _ h => h

lemma reflect_reify : ∀ t g,
    (∀ (l : List T) k, l.foldr .fn t ∈ g → (∀ a ∈ l, search k g a = true) → R g t) ∧
    (R g t → ∃ k, search k g t = true)
  | .base i, g => ⟨fun l k h ha => ⟨k+1, (search_succ ..).2 (.inr ⟨l, h, ha⟩)⟩, id⟩
  | .fn a b, g => by
    refine ⟨fun l k h hk g' hs ha => ?_, fun h => ?_⟩
    · obtain ⟨j, hj⟩ := (reflect_reify a g').2 ha
      refine (reflect_reify b g').1 (l ++ [a]) (j + k) (by simpa using hs h) ?_
      simp only [mem_append, mem_singleton]
      rintro c (hc | rfl)
      · exact search_mono (by omega) hs (hk c hc)
      · exact search_mono (by omega) sameCtx hj
    · obtain ⟨k, hk⟩ := (reflect_reify b _).2 (h _ (subset_cons_self a g)
        ((reflect_reify a _).1 [] 0 mem_cons_self (by simp)))
      exact ⟨k+1, (search_succ ..).2 (.inl ⟨a, b, rfl, hk⟩)⟩

lemma fundamental {g t} (h : Derives g t) : ∀ g', (∀ x ∈ g, R g' x) → R g' t := by
  induction h with
  | var hx => exact fun _ env => env _ hx
  | app _ _ ih1 ih2 => exact fun g' env => ih1 g' env g' sameCtx (ih2 g' env)
  | lam _ ih =>
    exact fun g' env g'' hs ha => ih g'' (forall_mem_cons.2 ⟨ha, fun x hx => R_mono _ hs (env x hx)⟩)

lemma mem_universeOf (g : List T) (t y : T) :
    y ∈ universeOf g t ↔ y ∈ parts t ∨ ∃ x ∈ g, y ∈ parts x := by
  induction g <;> simp_all [universeOf, or_left_comm]

lemma universeOf_closed (g : List T) (t : T) :
    ∀ s ∈ universeOf g t, parts s ⊆ universeOf g t := by
  intro s hs z hz
  simp only [mem_universeOf] at hs ⊢
  exact hs.imp (parts_trans · hz) fun ⟨x, hx, h⟩ => ⟨x, hx, parts_trans h hz⟩

open Finset

lemma depth (U : Finset T) (hU : ∀ s ∈ U, parts s ⊆ U) (k : Nat) : ∀ g : List T, (∀ x ∈ g, x ∈ U) → ∀ t ∈ U,
    search k g t = true →
    search ((U \ g.toFinset).card * U.card + (U.filter (search k g ·)).card) g t = true := by
  induction k with
  | zero => simp [search]
  | succ k ih =>
    intro g hg t ht h
    have hm : U.filter (search k g ·) ⊆ U.filter (search (k+1) g ·) :=
      monotone_filter_right _ fun _ _ => search_mono k.le_succ sameCtx
    by_cases hk : search k g t = true
    · exact search_mono (Nat.add_le_add_left (card_le_card hm) _) sameCtx (ih g hg t ht hk)
    have := card_lt_card ⟨hm, fun h' => hk (Finset.mem_filter.1 (h' (Finset.mem_filter.2 ⟨ht, h⟩))).2⟩
    refine search_mono (k := (U \ g.toFinset).card * U.card + (U.filter (search k g ·)).card + 1) (by omega)
      sameCtx ((search_succ ..).2 ?_)
    rcases (search_succ ..).1 h with ⟨a, b, rfl, hs⟩ | ⟨l, hl, ha⟩
    · have hbU : b ∈ U := hU _ ht (by simp [parts, self_mem_parts])
      refine .inl ⟨a, b, rfl, ?_⟩
      by_cases hag : a ∈ g
      · exact search_mono le_rfl (subset_cons_self _ _)
          (ih g hg b hbU (search_mono le_rfl (List.cons_subset.2 ⟨hag, sameCtx⟩) hs))
      · have haU : a ∈ U := hU _ ht (by simp [parts, self_mem_parts])
        refine search_mono ?_ sameCtx (ih _ (List.forall_mem_cons.2 ⟨haU, hg⟩) b hbU hs)
        have e := card_erase_add_one (mem_sdiff.2 ⟨haU, mt List.mem_toFinset.1 hag⟩)
        have := card_filter_le U (search k (a :: g) ·)
        rw [List.toFinset_cons, sdiff_insert, ← e, add_one_mul]
        omega
    · exact .inr ⟨l, hl, fun a h => ih g hg a (hU _ (hg _ hl) (args_parts _ l a h)) (ha a h)⟩

theorem solve_iff (g : List T) (t : T) : solve g t = true ↔ Derives g t := by
  constructor
  · suffices ∀ k g t, search k g t = true → Derives g t from this _ _ _
    intro k
    induction k with
    | zero => simp [search]
    | succ k ih =>
      intro g t h
      rcases (search_succ ..).1 h with ⟨a, b, rfl, hs⟩ | ⟨l, hl, ha⟩
      · exact .lam (ih _ _ hs)
      · exact spine l (.var hl) fun a h => ih _ _ (ha a h)
  · intro h
    obtain ⟨k, hk⟩ := (reflect_reify t g).2
      (fundamental h g fun x hx => (reflect_reify x g).1 [] 0 hx (by simp))
    simp only [solve]
    refine search_mono ?_ sameCtx
      (depth _ (universeOf_closed g t) k g
        (fun x hx => (mem_universeOf g t x).2 (.inr ⟨x, hx, self_mem_parts x⟩)) t
        (by simp [mem_universeOf, self_mem_parts]) hk)
    rw [Nat.mul_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)) (card_filter_le _ _)

end OMA.P_mo_140045_c2

theorem OMA.solution : type_of% @OMA.S_mo_140045_c2.main :=
  ⟨OMA.P_mo_140045_c2.solve_iff,
    .inl ⟨_, List.mem_cons_self, [_], (OMA.P_mo_140045_c2.mem_choices ..).2 rfl, rfl⟩,
    fun h => absurd ((OMA.P_mo_140045_c2.solve_iff _ _).2 h) (by decide)⟩
