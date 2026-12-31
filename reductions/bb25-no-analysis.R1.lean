import OMAStatements.S_bb25_no_analysis
import Mathlib

-- Reduction bb25-no-analysis.R1
-- Credit: @Pampasgras
-- Credit: @bobjones523 (notes of 26 Dec 2026: the two-stack return rules, and the only way a new 1 can lose its 3)
-- The machine halts only when state A runs left from one 1 to the next without meeting a 3. So every new 1 must
-- have a 3 between it and the previous 1. After step 201 the left end of the tape comes back as
-- 1 04 04 3 44 41 forever, and right of it a new 1 always gets a fresh 3, with one exception: a 3 has been turned
-- into a 4, and state B then takes the last 3 before the previous 1 while 2 (33)^m (32)^j 3 and a blank are on its
-- right. H1 says that this never happens right next to the fixed left end, H2 that it never happens further right.
-- Tested by computation, not proved: neither event occurs in the first 10^10 steps, while the same right side with
-- a second 3 on the left occurs more than 10^7 times. Both events do occur from some random tapes with the same
-- left end, only soon after the start; so neither is a fact about a few neighbouring cells.
namespace OMA.R_bb25_no_analysis_R1
open OMA.S_bb25_no_analysis
open State Symbol

/-- The loss event right next to the fixed left end `1 04 04 3 44 41`: state B reads a 3, there is no other 3
between it and the last 1 on its left, and `2 (33)^m (32)^j 3` and then a blank or nothing is on its right. -/
def H1 : Prop :=
  ∀ (n m j : ℕ) (f t : List Symbol), s1 ∉ f → s3 ∉ f → t.headD s0 = s0 →
    run n ≠ some ⟨B, f ++ [s1, s4, s4, s4, s3, s4, s0, s4, s0, s1], s3,
      s2 :: ((List.replicate m [s3, s3]).flatten ++ ((List.replicate j [s3, s2]).flatten ++ s3 :: t))⟩

/-- The same event further to the right: at least one more 1 stands between it and the fixed left end. -/
def H2 : Prop :=
  ∀ (n m j : ℕ) (f g t : List Symbol), s1 ∉ f → s3 ∉ f → t.headD s0 = s0 →
    run n ≠ some ⟨B, f ++ s1 :: (g ++ [s1, s4, s4, s4, s3, s4, s0, s4, s0, s1]), s3,
      s2 :: ((List.replicate m [s3, s3]).flatten ++ ((List.replicate j [s3, s2]).flatten ++ s3 :: t))⟩

/-- Left words, nearest cell first, built from 4 0, 4 4, 3 and 1 4 on the fixed left end. Kind 0: nothing since the
last 1. Kind 1: something, but no 3. Kind 2: a 3 since the last 1. A new 1 may only be put on kind 2. -/
theorem left_words : ∃ K : ℕ → List Symbol → Prop,
    K 0 [s1, s4, s4, s4, s3, s4, s0, s4, s0, s1] ∧
    (∀ l, K 2 l → K 2 (s4 :: s0 :: l)) ∧
    (∀ k l, K k l → k ≠ 2 → K 1 (s4 :: s0 :: l)) ∧
    (∀ k l, K k l → k ≠ 0 → K k (s4 :: s4 :: l)) ∧
    (∀ k l, K k l → k ≠ 0 → K 2 (s3 :: l)) ∧
    (∀ l, K 2 l → K 0 (s1 :: s4 :: l)) ∧
    (∀ k l, K k l → (k = 0 ∧ l = [s1, s4, s4, s4, s3, s4, s0, s4, s0, s1]) ∨
      (∃ k' l', l = s4 :: s0 :: l' ∧ K k' l' ∧ (k = 2 → k' = 2) ∧ k ≠ 0) ∨
      (∃ l', l = s4 :: s4 :: l' ∧ K k l' ∧ k ≠ 0) ∨
      (∃ k' l', l = s3 :: l' ∧ K k' l' ∧ k = 2 ∧ k' ≠ 0) ∨
      (∃ l', l = s1 :: s4 :: l' ∧ K 2 l' ∧ k = 0)) ∧
    (∀ k l, K k l → k ≤ 2) ∧
    (∀ l, K 1 l → ∃ f, s1 ∉ f ∧ s3 ∉ f ∧ (l = f ++ [s1, s4, s4, s4, s3, s4, s0, s4, s0, s1] ∨
      ∃ g, l = f ++ s1 :: (g ++ [s1, s4, s4, s4, s3, s4, s0, s4, s0, s1]))) := by
  let r : ℕ × List Symbol → ℕ × List Symbol → Prop := fun p q =>
    (q.2 = s4 :: s0 :: p.2 ∧ p.1 = 2 ∧ q.1 = 2) ∨ (q.2 = s4 :: s0 :: p.2 ∧ p.1 ≠ 2 ∧ q.1 = 1) ∨
    (q.2 = s4 :: s4 :: p.2 ∧ q.1 = p.1 ∧ p.1 ≠ 0) ∨ (q.2 = s3 :: p.2 ∧ q.1 = 2 ∧ p.1 ≠ 0) ∨
    (q.2 = s1 :: s4 :: p.2 ∧ q.1 = 0 ∧ p.1 = 2)
  let base : ℕ × List Symbol := (0, [s1, s4, s4, s4, s3, s4, s0, s4, s0, s1])
  have form : ∀ q, Relation.ReflTransGen r base q → q.1 ≤ 2 ∧ (∃ g, q.2 = g ++ base.2) ∧
      (q.1 ≠ 2 → ∃ f, s1 ∉ f ∧ s3 ∉ f ∧ (q.2 = f ++ base.2 ∨ ∃ g, q.2 = f ++ s1 :: (g ++ base.2))) := by
    intro q h
    induction h with
    | refl => exact ⟨by simp [base], ⟨[], rfl⟩, fun _ => ⟨[], by simp, by simp, .inl rfl⟩⟩
    | tail _ hr ih =>
      obtain ⟨le, ⟨g, hg⟩, hf⟩ := ih
      rcases hr with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      · exact ⟨by omega, ⟨s4 :: s0 :: g, by rw [e, hg]; rfl⟩, fun h => absurd h2 h⟩
      · refine ⟨by omega, ⟨s4 :: s0 :: g, by rw [e, hg]; rfl⟩, fun _ => ?_⟩
        obtain ⟨f, f1, f3, hf | ⟨g', hf⟩⟩ := hf h1
        · exact ⟨s4 :: s0 :: f, by simp [f1], by simp [f3], .inl (by rw [e, hf]; rfl)⟩
        · exact ⟨s4 :: s0 :: f, by simp [f1], by simp [f3], .inr ⟨g', by rw [e, hf]; rfl⟩⟩
      · refine ⟨by omega, ⟨s4 :: s4 :: g, by rw [e, hg]; rfl⟩, fun h => ?_⟩
        obtain ⟨f, f1, f3, hf | ⟨g', hf⟩⟩ := hf (by omega)
        · exact ⟨s4 :: s4 :: f, by simp [f1], by simp [f3], .inl (by rw [e, hf]; rfl)⟩
        · exact ⟨s4 :: s4 :: f, by simp [f1], by simp [f3], .inr ⟨g', by rw [e, hf]; rfl⟩⟩
      · exact ⟨by omega, ⟨s3 :: g, by rw [e, hg]; rfl⟩, fun h => absurd h1 h⟩
      · exact ⟨by omega, ⟨s1 :: s4 :: g, by rw [e, hg]; rfl⟩,
          fun _ => ⟨[], by simp, by simp, .inr ⟨s4 :: g, by rw [e, hg]; rfl⟩⟩⟩
  refine ⟨fun k l => Relation.ReflTransGen r base (k, l), .refl,
    fun l h => h.tail (.inl ⟨rfl, rfl, rfl⟩), fun k l h hk => h.tail (.inr (.inl ⟨rfl, hk, rfl⟩)),
    fun k l h hk => h.tail (.inr (.inr (.inl ⟨rfl, rfl, hk⟩))),
    fun k l h hk => h.tail (.inr (.inr (.inr (.inl ⟨rfl, rfl, hk⟩)))),
    fun l h => h.tail (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))), ?_, fun k l h => (form _ h).1,
    fun l h => (form _ h).2.2 (by simp)⟩
  intro k l h
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨⟨k', l'⟩, h', hr⟩
  · simp only [base, Prod.mk.injEq] at e
    exact .inl ⟨e.1.symm ▸ rfl, e.2.symm ▸ rfl⟩
  · simp only [r] at hr
    rcases hr with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · exact .inr (.inl ⟨k', l', e, h', fun _ => h1, by omega⟩)
    · exact .inr (.inl ⟨k', l', e, h', fun h => by omega, by omega⟩)
    · subst h1
      exact .inr (.inr (.inl ⟨l', e, h', h2⟩))
    · exact .inr (.inr (.inr (.inl ⟨k', l', e, h', h1, h2⟩)))
    · subst h2
      exact .inr (.inr (.inr (.inr ⟨l', e, h', h1⟩)))

/-- Right words. `F`: pairs 32 or 33, then nothing, a 0 or a 2; so a 3 is written before a new 1. `G`: only 0, 2
and 3, and after every 0 comes nothing, a 0, or 32 followed by a word in `F`. -/
theorem right_words : ∃ F G : List Symbol → Prop,
    F [] ∧ (∀ t, F (s0 :: t)) ∧ (∀ t, F (s2 :: t)) ∧ (∀ t, F t → F (s3 :: s2 :: t)) ∧
    (∀ t, F t → F (s3 :: s3 :: t)) ∧
    (∀ t, F (s3 :: t) → ∃ x u, t = x :: u ∧ (x = s2 ∨ x = s3) ∧ F u) ∧
    G [] ∧ (∀ x t, x ≠ s0 → x ≠ s1 → x ≠ s4 → G t → G (x :: t)) ∧
    (∀ t, G t → (t = [] ∨ (∃ u, t = s0 :: u) ∨ ∃ u, t = s3 :: s2 :: u ∧ F u) → G (s0 :: t)) ∧
    (∀ x t, G (x :: t) → G t ∧ x ≠ s1 ∧ x ≠ s4) ∧
    (∀ t, G (s0 :: t) → (t = [] ∨ (∃ u, t = s0 :: u) ∨ ∃ u, t = s3 :: s2 :: u ∧ F u)) := by
  let r : List Symbol → List Symbol → Prop := fun x y => y = s3 :: s2 :: x ∨ y = s3 :: s3 :: x
  let F : List Symbol → Prop := fun u => ∃ v, (v = [] ∨ (∃ t, v = s0 :: t) ∨ ∃ t, v = s2 :: t) ∧
    Relation.ReflTransGen r v u
  let G : List Symbol → Prop := fun u => (∀ x ∈ u, x ≠ s1 ∧ x ≠ s4) ∧
    ∀ X Y, u = X ++ s0 :: Y → (Y = [] ∨ (∃ t, Y = s0 :: t) ∨ ∃ t, Y = s3 :: s2 :: t ∧ F t)
  refine ⟨F, G, ⟨[], .inl rfl, .refl⟩, fun t => ⟨_, .inr (.inl ⟨t, rfl⟩), .refl⟩,
    fun t => ⟨_, .inr (.inr ⟨t, rfl⟩), .refl⟩, ?_, ?_, ?_, ⟨by simp, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rintro t ⟨v, hv, h⟩
    exact ⟨v, hv, h.tail (.inl rfl)⟩
  · rintro t ⟨v, hv, h⟩
    exact ⟨v, hv, h.tail (.inr rfl)⟩
  · rintro t ⟨v, hv, h⟩
    rcases Relation.ReflTransGen.cases_tail h with e | ⟨w, h', e | e⟩
    · subst e
      rcases hv with e | ⟨_, e⟩ | ⟨_, e⟩ <;> simp at e
    · exact ⟨s2, w, by simpa using e, .inl rfl, v, hv, h'⟩
    · exact ⟨s3, w, by simpa using e, .inr rfl, v, hv, h'⟩
  · rintro x t x0 x1 x4 ⟨h1, h2⟩
    refine ⟨by simpa [x1, x4] using h1, ?_⟩
    rintro (_ | ⟨y, X⟩) Y e
    · simp only [List.nil_append, List.cons.injEq] at e
      exact absurd e.1 x0
    · simp only [List.cons_append, List.cons.injEq] at e
      exact h2 X Y e.2
  · rintro t ⟨h1, h2⟩ ht
    refine ⟨by simpa using h1, ?_⟩
    rintro (_ | ⟨y, X⟩) Y e
    · simp only [List.nil_append, List.cons.injEq, true_and] at e
      exact e ▸ ht
    · simp only [List.cons_append, List.cons.injEq] at e
      exact h2 X Y e.2
  · rintro x t ⟨h1, h2⟩
    exact ⟨⟨fun y hy => h1 y (List.mem_cons_of_mem _ hy), fun X Y e => h2 (x :: X) Y (by rw [e]; rfl)⟩,
      h1 x List.mem_cons_self⟩
  · rintro t ⟨_, h2⟩
    exact h2 [] t rfl

theorem adv (n m : ℕ) {c c' : Cfg} (h : run n = some c)
    (h' : (fun o : Option Cfg => o.bind step)^[m] (some c) = some c') : run (n + m) = some c' := by
  rw [← h', ← h]
  clear h h'
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem shift (i : ℕ) (t : List Symbol) :
    s3 :: ((List.replicate i [s2, s3]).flatten ++ t) = (List.replicate i [s3, s2]).flatten ++ s3 :: t := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append, ih]

set_option maxRecDepth 20000 in
theorem start : run 201 = some ⟨B, [s1, s4, s4, s4, s3, s4, s0, s4, s0, s1], s0, [s3, s2, s0, s3, s2]⟩ := by
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_bb25_no_analysis.main := by
  intro near far
  obtain ⟨K, K0, Kb2, Kb, KC, Ka, Kd, Kinv, Kle, Kform⟩ := left_words
  obtain ⟨F, G, Fnil, Fz, F2, F32, F33, Finv, Gnil, Gc, Gz, Gt, Gh⟩ := right_words
  let fresh : List Symbol → Prop := fun t => t = [] ∨ (∃ u, t = s0 :: u) ∨ ∃ u, t = s3 :: s2 :: u ∧ F u
  have freshF : ∀ t, fresh t → F t := by
    rintro t (rfl | ⟨u, rfl⟩ | ⟨u, rfl, h⟩)
    exacts [Fnil, Fz u, F32 u h]
  have b' : ∀ k l, K k l → ∃ k', K k' (s4 :: s0 :: l) ∧ k' ≠ 0 ∧ (k = 2 → k' = 2) := by
    intro k l h
    by_cases h2 : k = 2
    · subst h2
      exact ⟨2, Kb2 l h, by simp, fun _ => rfl⟩
    · exact ⟨1, Kb k l h h2, by simp, fun e => absurd e h2⟩
  let Inv : Cfg → Prop := fun c =>
    -- state B reads the right word
    (∃ k l R, K k l ∧ G R ∧ (k = 0 → fresh R) ∧ (k ≠ 2 → F R) ∧ c = ⟨B, l, R.headD s0, R.tail⟩) ∨
    -- one 3 has been read
    (∃ k l R, K k l ∧ G R ∧ (k ≠ 2 → ∃ x u, R = x :: u ∧ (x = s2 ∨ x = s3 ∧ k ≠ 0) ∧ F u) ∧
      c = ⟨A, s4 :: l, R.headD s0, R.tail⟩) ∨
    -- state B runs left
    (∃ k l U, K k l ∧ G U ∧ F U ∧ c = ⟨B, l.tail, l.headD s0, s2 :: U⟩) ∨
    -- state B runs left with an unpaired 3 before the next blank
    (∃ k l m j t, K k l ∧ k ≠ 0 ∧ t.headD s0 = s0 ∧
      G ((List.replicate m [s3, s3]).flatten ++ ((List.replicate j [s3, s2]).flatten ++ s3 :: t)) ∧
      c = ⟨B, l.tail, l.headD s0,
        s2 :: ((List.replicate m [s3, s3]).flatten ++ ((List.replicate j [s3, s2]).flatten ++ s3 :: t))⟩) ∨
    -- state A runs left after removing a 1
    (∃ l i T, K 2 l ∧ G T ∧ fresh T ∧
      c = ⟨A, l.tail, l.headD s0, (List.replicate i [s3, s2]).flatten ++ s0 :: T⟩) ∨
    -- a single 4 has replaced a 3; state B reads 32 32 ... 0
    (∃ k l i j T, K k l ∧ k ≠ 0 ∧ G T ∧ fresh T ∧ c = ⟨B, (List.replicate i [s4, s0]).flatten ++ s4 :: l,
      ((List.replicate j [s3, s2]).flatten ++ s0 :: T).headD s0,
      ((List.replicate j [s3, s2]).flatten ++ s0 :: T).tail⟩) ∨
    -- and runs back over what it wrote
    (∃ k l i j T, K k l ∧ k ≠ 0 ∧ G T ∧ fresh T ∧
      c = ⟨B, ((List.replicate i [s4, s0]).flatten ++ s4 :: l).tail,
        ((List.replicate i [s4, s0]).flatten ++ s4 :: l).headD s0,
        s2 :: ((List.replicate j [s2, s3]).flatten ++ T)⟩)
  have next (n : ℕ) (c : Cfg) (hc : run n = some c) (hi : Inv c) :
      ∃ m c', run (n + (m + 1)) = some c' ∧ Inv c' := by
    rcases hi with ⟨k, l, R, hK, hG, h0, h1, rfl⟩ | ⟨k, l, R, hK, hG, h2, rfl⟩ | ⟨k, l, U, hK, hG, hF, rfl⟩ |
      ⟨k, l, m, j, t, hK, k0, ht, hG, rfl⟩ | ⟨l, i, T, hK, hG, hf, rfl⟩ |
      ⟨k, l, i, j, T, hK, k0, hG, hf, rfl⟩ | ⟨k, l, i, j, T, hK, k0, hG, hf, rfl⟩
    · -- read
      rcases R with _ | ⟨x, T⟩
      · exact ⟨0, _, adv n 1 hc rfl, .inr (.inr (.inl ⟨k, l, [], hK, hG, Fnil, rfl⟩))⟩
      · obtain ⟨gT, x1, x4⟩ := Gt _ _ hG
        cases x
        · exact ⟨0, _, adv n 1 hc rfl, .inr (.inr (.inl ⟨k, l, T, hK, gT, freshF T (Gh T hG), rfl⟩))⟩
        · exact absurd rfl x1
        · have k0 : k ≠ 0 := by
            intro e
            rcases h0 e with e | ⟨_, e⟩ | ⟨_, e, _⟩ <;> simp at e
          exact ⟨0, _, adv n 1 hc rfl, .inl ⟨2, s3 :: l, T, Ka k l hK k0, gT, by simp, by simp, rfl⟩⟩
        · refine ⟨0, _, adv n 1 hc rfl, .inr (.inl ⟨k, l, T, hK, gT, fun k2 => ?_, rfl⟩)⟩
          by_cases e : k = 0
          · rcases h0 e with e | ⟨_, e⟩ | ⟨u, e, hu⟩
            · simp at e
            · simp at e
            · exact ⟨s2, u, by simpa using e, .inl rfl, hu⟩
          · obtain ⟨x, u, e1, e2, e3⟩ := Finv T (h1 k2)
            exact ⟨x, u, e1, e2.imp id fun h => ⟨h, e⟩, e3⟩
        · exact absurd rfl x4
    · -- one 3 read
      have blank : ∀ T, (R = [] ∧ T = [] ∨ R = s0 :: T) → k = 2 := by
        intro T hT
        by_contra k2
        obtain ⟨x, u, e, hx, _⟩ := h2 k2
        rcases hT with ⟨h, _⟩ | h
        · rw [h] at e; simp at e
        · rw [h] at e
          simp only [List.cons.injEq] at e
          rcases hx with hx | ⟨hx, _⟩ <;> rw [← e.1] at hx <;> cases hx
      rcases R with _ | ⟨x, T⟩
      · obtain rfl := blank [] (.inl ⟨rfl, rfl⟩)
        exact ⟨0, _, adv n 1 hc rfl, .inl ⟨0, s1 :: s4 :: l, [], Kd l hK, Gnil, fun _ => .inl rfl,
          fun _ => Fnil, rfl⟩⟩
      · obtain ⟨gT, x1, x4⟩ := Gt _ _ hG
        cases x
        · obtain rfl := blank T (.inr rfl)
          exact ⟨0, _, adv n 1 hc rfl, .inl ⟨0, s1 :: s4 :: l, T, Kd l hK, gT, fun _ => Gh T hG,
            fun _ => freshF T (Gh T hG), rfl⟩⟩
        · exact absurd rfl x1
        · obtain ⟨k', hK', k0', k2'⟩ := b' k l hK
          refine ⟨2, _, adv n 3 hc rfl, .inl ⟨k', s4 :: s0 :: l, T, hK', gT, fun e => absurd e k0', fun e => ?_, rfl⟩⟩
          obtain ⟨x, u, e1, _, e3⟩ := h2 (fun h => e (k2' h))
          simp only [List.cons.injEq] at e1
          exact e1.2 ▸ e3
        · have k0 : k ≠ 0 := by
            intro e
            obtain ⟨x, u, e1, e2 | e2, _⟩ := h2 (by omega)
            · simp only [List.cons.injEq] at e1
              rw [← e1.1] at e2
              cases e2
            · exact e2.2 e
          refine ⟨0, _, adv n 1 hc rfl, .inl ⟨k, s4 :: s4 :: l, T, KC k l hK k0, gT, fun e => absurd e k0, fun e => ?_, rfl⟩⟩
          obtain ⟨x, u, e1, _, e3⟩ := h2 e
          simp only [List.cons.injEq] at e1
          exact e1.2 ▸ e3
        · exact absurd rfl x4
    · -- B runs left
      have g2 : G (s2 :: U) := Gc _ _ (by simp) (by simp) (by simp) hG
      have g3 : G (s3 :: U) := Gc _ _ (by simp) (by simp) (by simp) hG
      rcases Kinv k l hK with ⟨_, rfl⟩ | ⟨k', l', rfl, hK', -, -⟩ | ⟨l', rfl, hK', -⟩ |
        ⟨k', l', rfl, hK', -, k0'⟩ | ⟨l', rfl, hK', -⟩
      · exact ⟨49, ⟨B, [s1, s4, s4, s4, s3, s4, s0, s4, s0, s1], s3, s2 :: U⟩, adv n 50 hc rfl,
          .inl ⟨0, _, s3 :: s2 :: U, K0, Gc _ _ (by simp) (by simp) (by simp) g2,
            fun _ => .inr (.inr ⟨U, rfl, hF⟩), fun _ => F32 U hF, rfl⟩⟩
      · exact ⟨3, ⟨B, l'.tail, l'.headD s0, s2 :: s2 :: s3 :: U⟩, adv n 4 hc rfl,
          .inr (.inr (.inl ⟨k', l', s2 :: s3 :: U, hK', Gc _ _ (by simp) (by simp) (by simp) g3, F2 _, rfl⟩))⟩
      · exact ⟨5, ⟨B, l'.tail, l'.headD s0, s2 :: s3 :: s3 :: U⟩, adv n 6 hc rfl,
          .inr (.inr (.inl ⟨k, l', s3 :: s3 :: U, hK', Gc _ _ (by simp) (by simp) (by simp) g3, F33 U hF, rfl⟩))⟩
      · exact ⟨0, ⟨A, s4 :: l', s2, U⟩, adv n 1 hc rfl,
          .inr (.inl ⟨k', l', s2 :: U, hK', g2, fun _ => ⟨s2, U, rfl, .inl rfl, hF⟩, rfl⟩)⟩
      · exact ⟨1, ⟨A, l'.tail, l'.headD s0, s0 :: s3 :: s2 :: U⟩, adv n 2 hc rfl,
          .inr (.inr (.inr (.inr (.inl ⟨l', 0, s3 :: s2 :: U, hK', Gc _ _ (by simp) (by simp) (by simp) g2,
            .inr (.inr ⟨U, rfl, hF⟩), rfl⟩))))⟩
    · -- B runs left with an unpaired 3
      rcases Kinv k l hK with ⟨h, _⟩ | ⟨k', l', rfl, hK', -, -⟩ | ⟨l', rfl, hK', -⟩ |
        ⟨k', l', rfl, hK', -, k0'⟩ | ⟨l', _, _, h⟩
      · exact absurd h k0
      · exact ⟨3, _, adv n 4 hc rfl, .inr (.inr (.inl ⟨k', l', _, hK',
          Gc s2 _ (by simp) (by simp) (by simp) (Gc s3 _ (by simp) (by simp) (by simp) hG), F2 _, rfl⟩))⟩
      · exact ⟨5, _, adv n 6 hc rfl, .inr (.inr (.inr (.inl ⟨k, l', m + 1, j, t, hK', k0, ht,
          Gc s3 _ (by simp) (by simp) (by simp) (Gc s3 _ (by simp) (by simp) (by simp) hG), rfl⟩)))⟩
      · have k2 : k' = 2 := by
          by_contra k2
          have : k' = 1 := by have := Kle _ _ hK'; omega
          subst this
          obtain ⟨f, f1, f3, rfl | ⟨g, rfl⟩⟩ := Kform l' hK'
          · exact near n m j f t f1 f3 ht hc
          · exact far n m j f g t f1 f3 ht hc
        exact ⟨0, _, adv n 1 hc rfl, .inr (.inl ⟨k', l', s2 :: _, hK',
          Gc s2 _ (by simp) (by simp) (by simp) hG, fun h => absurd k2 h, rfl⟩)⟩
      · exact absurd h k0
    · -- A runs left
      have gz : ∀ i, G ((List.replicate i [s3, s2]).flatten ++ s0 :: T) := by
        intro i
        induction i with
        | zero => exact Gz T hG hf
        | succ i ih => exact Gc s3 _ (by simp) (by simp) (by simp) (Gc s2 _ (by simp) (by simp) (by simp) ih)
      have ff : ∀ i, F ((List.replicate i [s3, s2]).flatten ++ s0 :: T) := by
        intro i
        induction i with
        | zero => exact Fz T
        | succ i ih => exact F32 _ ih
      have fr : fresh ((List.replicate i [s3, s2]).flatten ++ s0 :: T) := by
        cases i with
        | zero => exact .inr (.inl ⟨T, rfl⟩)
        | succ i => exact .inr (.inr ⟨_, rfl, ff i⟩)
      rcases Kinv 2 l hK with ⟨h, _⟩ | ⟨k', l', rfl, hK', k2, -⟩ | ⟨l', rfl, hK', -⟩ |
        ⟨k', l', rfl, hK', -, k0'⟩ | ⟨l', _, _, h⟩
      · simp at h
      · obtain rfl := k2 rfl
        exact ⟨3, _, adv n 4 hc rfl, .inr (.inr (.inr (.inr (.inl ⟨l', i + 1, T, hK', hG, hf, rfl⟩))))⟩
      · exact ⟨1, _, adv n 2 hc rfl, .inr (.inr (.inr (.inr (.inl ⟨l', 0, s0 :: _, hK', Gz _ (gz i) fr,
          .inr (.inl ⟨_, rfl⟩), rfl⟩))))⟩
      · exact ⟨0, _, adv n 1 hc rfl, .inr (.inr (.inr (.inr (.inr (.inl ⟨k', l', 0, i, T, hK', k0', hG, hf, rfl⟩)))))⟩
      · simp at h
    · -- a single 4 has replaced a 3
      cases j with
      | zero => exact ⟨0, _, adv n 1 hc rfl,
          .inr (.inr (.inr (.inr (.inr (.inr ⟨k, l, i, 0, T, hK, k0, hG, hf, rfl⟩)))))⟩
      | succ j => exact ⟨3, _, adv n 4 hc rfl,
          .inr (.inr (.inr (.inr (.inr (.inl ⟨k, l, i + 1, j, T, hK, k0, hG, hf, rfl⟩)))))⟩
    · -- back over what it wrote
      cases i with
      | succ i => exact ⟨3, _, adv n 4 hc rfl,
          .inr (.inr (.inr (.inr (.inr (.inr ⟨k, l, i, j + 1, T, hK, k0, hG, hf, rfl⟩)))))⟩
      | zero =>
        have g23 : ∀ j, G ((List.replicate j [s2, s3]).flatten ++ T) := by
          intro j
          induction j with
          | zero => exact hG
          | succ j ih => exact Gc s2 _ (by simp) (by simp) (by simp) (Gc s3 _ (by simp) (by simp) (by simp) ih)
        have g3 := Gc s3 _ (by simp) (by simp) (by simp) (g23 j)
        have run3 : run (n + (2 + 1)) = some ⟨B, l.tail, l.headD s0,
            s2 :: s3 :: ((List.replicate j [s2, s3]).flatten ++ T)⟩ := adv n 3 hc rfl
        rw [shift] at run3 g3
        rcases hf with rfl | ⟨u, rfl⟩ | ⟨u, rfl, hu⟩
        · exact ⟨2, _, run3, .inr (.inr (.inr (.inl ⟨k, l, 0, j, [], hK, k0, rfl, g3, rfl⟩)))⟩
        · exact ⟨2, _, run3, .inr (.inr (.inr (.inl ⟨k, l, 0, j, s0 :: u, hK, k0, rfl, g3, rfl⟩)))⟩
        · refine ⟨2, _, run3, .inr (.inr (.inl ⟨k, l, _, hK, g3, ?_, rfl⟩))⟩
          clear run3 g3 hc
          induction j with
          | zero => exact F33 _ (F2 u)
          | succ j ih => exact F32 _ ih
  have far' (N : ℕ) : ∃ n c, N ≤ n ∧ run n = some c ∧ Inv c := by
    induction N with
    | zero =>
      refine ⟨201, _, by omega, start, .inl ⟨0, _, [s0, s3, s2, s0, s3, s2], K0, ?_, fun _ => .inr (.inl ⟨_, rfl⟩),
        fun _ => Fz _, rfl⟩⟩
      have g1 : G [s3, s2] := Gc _ _ (by simp) (by simp) (by simp) (Gc _ _ (by simp) (by simp) (by simp) Gnil)
      have g2 : G [s0, s3, s2] := Gz _ g1 (.inr (.inr ⟨[], rfl, Fnil⟩))
      exact Gz _ (Gc _ _ (by simp) (by simp) (by simp) (Gc _ _ (by simp) (by simp) (by simp) g2))
        (.inr (.inr ⟨_, rfl, Fz _⟩))
    | succ N ih =>
      obtain ⟨n, c, hn, hc, hi⟩ := ih
      obtain ⟨m, c', hc', hi'⟩ := next n c hc hi
      exact ⟨n + (m + 1), c', by omega, hc', hi'⟩
  intro n hn
  obtain ⟨m, c, hm, hc, _⟩ := far' n
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have dead : ∀ d, run (n + d) = none := by
    intro d
    induction d with
    | zero => exact hn
    | succ d ih => show (run (n + d)).bind step = none; rw [ih]; rfl
  rw [dead d] at hc
  cases hc

end OMA.R_bb25_no_analysis_R1
