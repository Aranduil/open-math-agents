import OMAStatements.S_mo_285532

-- Reduction mo-285532.R1 of Knots with high unknotting number relative to their genus
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_285532_R1

open OMA.S_mo_285532 Set
open scoped ContDiff

/-
We use zero-based signed bands. For i < j, (i,j) denotes the positive
Birman-Ko-Lee generator a_{j,i}, and (j,i) its inverse. See Birman,
Ko and Lee, arXiv:math/9712211, Proposition 2.1 for the presentation.
The test on the orbit of 0 says that the closure is a knot. Its band
surface has n disks and n+1 bands, hence Euler characteristic -1.
See also Borodzik and Feller, arXiv:1802.02493, Section 2.

H1 is the geometric transfer needed for exact word scores. A route is
Markov's theorem for regular slices and Birman's singular braid theorem
at the double point, braiding once before taking the two resolutions.
Only one pair of sufficiently close slices is needed in each neighborhood.
The surface assertion asks for existence, leaving minimality to the proof.
-/
def H1 : Prop :=
  ∀ F : ℕ → List (ℕ × ℕ) → ℕ, F 1 [] = 0 →
  (∀ (n : ℕ) (w : List (ℕ × ℕ)), (∀ p ∈ w, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) →
    ∀ i j k l : ℕ, i < n → j < n → k < n → l < n →
    let f := fun x => F n (x ++ w)
    F (n+1) ((n-1,n)::w) = F n w ∧ F (n+1) ((n,n-1)::w) = F n w ∧
    (i ≠ j → f [(i,j)] = F n (w ++ [(i,j)]) ∧ f [(i,j),(j,i)] = F n w ∧
      f [(i,j)] ≤ f [(j,i)] + 1) ∧
    (i < j → j < k →
      f [(j,k),(i,j)] = f [(i,k),(j,k)] ∧ f [(j,k),(i,j)] = f [(i,j),(i,k)]) ∧
    (i < j → j < k → k < l →
      f [(i,j),(k,l)] = f [(k,l),(i,j)] ∧ f [(i,l),(j,k)] = f [(j,k),(i,l)])) →
  ∃ V : Loop → ℕ, V Round = 0 ∧
    (∀ H : ℝ → Loop, ContDiff ℝ ∞ (fun z : ℝ × ℝ => H z.1 z.2) →
      (∀ t, Function.Periodic (H t) 1) → ∀ c, (∀ s, deriv (H c) s ≠ 0) →
      (InjOn (H c) (Ico 0 1) → ContinuousAt (V ∘ H) c) ∧
      (OneCrossing H c → ∀ ε : ℝ, 0 < ε → ∃ d ∈ Ioo 0 ε, V (H (c-d)) ≤ V (H (c+d)) + 1)) ∧
    ∀ (n : ℕ) (w : List (ℕ × ℕ)), (∀ p ∈ w, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) ∧
    w.length = n+1 ∧
    (∀ i < n, ∃ j < n, (fun x => w.foldl (fun a p => Equiv.swap p.1 p.2 a) x)^[j] 0 = i) →
      ∃ K, Knot K ∧ Spans K 1 ∧ V K = F n w

/-
H2 concerns finite systems of integer difference inequalities. For fixed
B,n,C,r only finitely many words occur and scores may be clipped at
B*r+C+1. One can test feasibility by shortest paths from the empty
one-strand word. Allow unit errors on the braid and Markov moves. The
only move of cost r inserts or removes the square of the first generator.
Neither the scores nor the maximizing word need agree across cutoffs.
The open growth question requires n to be fixed before C varies.
-/
def H2 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, ∀ C : ℕ, ∃ r : ℕ, C ≤ r ∧
    ∃ F : ℕ → List (ℕ × ℕ) → ℕ, F 1 [] = 0 ∧
    (∃ w : List (ℕ × ℕ), ((∀ p ∈ w, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) ∧
    w.length = n+1 ∧
    (∀ i < n, ∃ j < n, (fun x => w.foldl (fun a p => Equiv.swap p.1 p.2 a) x)^[j] 0 = i)) ∧ B*r + C < F n w) ∧
    ∀ (n : ℕ) (w : List (ℕ × ℕ)), n ≤ r → w.length ≤ r →
      (∀ p ∈ w, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) →
      ∀ i j k l : ℕ, i < n → j < n → k < n → l < n →
      let f := fun x => F n (x ++ w)
      let near := fun x y : ℕ => x ≤ y + 1 ∧ y ≤ x + 1
      near (F (n+1) ((n-1,n)::w)) (F n w) ∧ near (F (n+1) ((n,n-1)::w)) (F n w) ∧
      (i ≠ j → near (f [(i,j)]) (F n (w ++ [(i,j)])) ∧ near (f [(i,j),(j,i)]) (F n w)) ∧
      (1 < n → f [(0,1),(0,1)] ≤ F n w + r ∧ F n w ≤ f [(0,1),(0,1)] + r) ∧
      (i < j → j < k →
        near (f [(j,k),(i,j)]) (f [(i,k),(j,k)]) ∧ near (f [(j,k),(i,j)]) (f [(i,j),(i,k)])) ∧
      (i < j → j < k → k < l →
        near (f [(i,j),(k,l)]) (f [(k,l),(i,j)]) ∧ near (f [(i,l),(j,k)]) (f [(j,k),(i,l)]))

-- The general existence of a finite trace and the disk case.
def H3 : Prop :=
  ∀ K, Knot K → (∃ m, UnknotsIn K m) ∧ (Spans K 0 → UnknotsIn K 0)

-- An unbounded family at genus one suffices for all three questions.
lemma from_genus_one (h : ∀ B : ℕ, ∃ u, Realized 1 u ∧ B < u) :
    (∃ g : ℕ, ∀ B : ℕ, ∃ u, Realized g u ∧ B < u) ∧
    (∃ u, Realized 1 u ∧ 3 < u) ∧
    (∀ B : ℕ, ∃ g u, Realized g u ∧ 2 * g + B < u) :=
  ⟨⟨1, h⟩, h 3, fun B => by
    obtain ⟨u, hu, hB⟩ := h (2 * 1 + B)
    exact ⟨1, u, hu, hB⟩⟩

lemma minimize_counts {B : ℕ} {K : Loop} (hk : Knot K) (hs : Spans K 1)
    (hn : ¬ Spans K 0) (he : ∃ m, UnknotsIn K m)
    (hl : ∀ m, UnknotsIn K m → B < m) : ∃ u, Realized 1 u ∧ B < u := by
  classical
  have hm := Nat.find_spec he
  refine ⟨Nat.find he, ⟨K, hk, ⟨hs, ?_⟩, hm, ?_⟩, hl _ hm⟩
  · intro d hd
    exact Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hn hd)
  · intro m h
    exact Nat.find_min' he h

-- Cutting at regular times needs no uniform spacing of the event times.
lemma crossing_sum (V : ℝ → ℕ) (times : Finset ℝ) {l r : ℝ} (hlr : l ≤ r)
    (inside : (↑times : Set ℝ) ⊆ Ioo l r)
    (reg : ∀ t ∈ Icc l r, t ∉ times → ContinuousAt V t)
    (jump : ∀ c ∈ times, ∀ x y, x < c → c < y →
      ∃ u ∈ Ioo x c, ∃ v ∈ Ioo c y, V u ≤ V v + 1) :
    V l ≤ V r + times.card := by
  classical
  induction times using Finset.induction_on_min generalizing l with
  | empty =>
    have hc : ContinuousOn V (Icc l r) :=
      fun t ht => (reg t ht (Finset.notMem_empty t)).continuousWithinAt
    have he := isPreconnected_Icc.constant hc (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr)
    simp [he]
  | insert c s hmin ih =>
    have cm : c ∈ insert c s := Finset.mem_insert_self _ _
    have hc : c ∈ Ioo l r := inside cm
    have sep : ∃ y : ℝ, c < y ∧ y ≤ r ∧ ∀ t ∈ s, y ≤ t := by
      by_cases hs : s.Nonempty
      · have hm := s.min'_mem hs
        exact ⟨s.min' hs, hmin _ hm, (inside (Finset.mem_insert_of_mem hm)).2.le,
          fun t ht => s.min'_le _ ht⟩
      · exact ⟨r, hc.2, le_rfl, fun t ht => False.elim (hs ⟨t, ht⟩)⟩
    obtain ⟨y, hcy, hyr, hs⟩ := sep
    obtain ⟨u, ⟨hlu, huc⟩, v, ⟨hcv, hvy⟩, hstep⟩ := jump c cm l y hc.1 hcy
    have left : ContinuousOn V (Icc l u) := by
      intro t ht
      have htc := ht.2.trans_lt huc
      apply ContinuousAt.continuousWithinAt
      apply reg t ⟨ht.1, (htc.trans hc.2).le⟩
      intro mt
      rcases Finset.mem_insert.mp mt with he | hm
      · exact htc.ne he
      · exact (hmin _ hm).not_ge htc.le
    have he := isPreconnected_Icc.constant left (left_mem_Icc.mpr hlu.le) (right_mem_Icc.mpr hlu.le)
    have right : V v ≤ V r + s.card := by
      apply ih (hvy.le.trans hyr)
      · intro t ht
        exact ⟨hvy.trans_le (hs t ht), (inside (Finset.mem_insert_of_mem ht)).2⟩
      · intro t ht hnt
        exact reg t ⟨hc.1.le.trans (hcv.le.trans ht.1), ht.2⟩
          (by simp [show t ≠ c from (hcv.trans_le ht.1).ne', hnt])
      · exact fun t ht => jump t (Finset.mem_insert_of_mem ht)
    have cn : c ∉ s := fun h => (hmin _ h).false
    rw [Finset.card_insert_of_notMem cn, he]
    omega

lemma trace_bound (V : Loop → ℕ) (zero : V Round = 0)
    (locality : ∀ H : ℝ → Loop, ContDiff ℝ ∞ (fun z : ℝ × ℝ => H z.1 z.2) →
      (∀ t, Function.Periodic (H t) 1) → ∀ c, (∀ s, deriv (H c) s ≠ 0) →
      (InjOn (H c) (Ico 0 1) → ContinuousAt (V ∘ H) c) ∧
      (OneCrossing H c → ∀ ε : ℝ, 0 < ε → ∃ d ∈ Ioo 0 ε, V (H (c-d)) ≤ V (H (c+d)) + 1))
    {K : Loop} {m : ℕ} (h : UnknotsIn K m) : V K ≤ m := by
  obtain ⟨H, T, sm, hl, hr, per, card, inside, hs⟩ := h
  have reg : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → ContinuousAt (V ∘ H) t := by
    intro t ht hn
    exact (locality H sm per t (hs t ht).1).1 ((hs t ht).2.2 hn)
  suffices hV : (V ∘ H) 0 ≤ (V ∘ H) 1 + T.card by
    simpa only [Function.comp_apply, hl, hr, zero, card, zero_add] using hV
  refine crossing_sum _ T zero_le_one inside reg ?_
  intro c hc x y hx hy
  have hh := hs c (Ioo_subset_Icc_self (inside hc))
  obtain ⟨d, ⟨hd, hb⟩, hj⟩ := (locality H sm per c hh.1).2 (hh.2.1 hc)
    (min (c-x) (y-c)) (lt_min (sub_pos.mpr hx) (sub_pos.mpr hy))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hb
  exact ⟨c-d, ⟨by linarith, by linarith⟩, c+d, ⟨by linarith, by linarith⟩, hj⟩

open Filter

-- Integer growth modulo bounded additive error. The extra value B+1
-- allows scores on irrelevant words to grow without any prescribed cap.
lemma price_limit {X Y : Type} (B : ℕ) (r : ℕ → ℕ) (a : ℕ → X → Y → ℕ) :
    ∃ F : X → Y → ℕ,
    (∀ n w, (∀ c, a c n w = 0) → F n w = 0) ∧
    (∀ n w m v, (∀ᶠ c in atTop, a c n w ≤ a c m v + 1 ∧ a c m v ≤ a c n w + 1) →
      F n w = F m v) ∧
    (∀ n w m v, (∀ᶠ c in atTop, a c n w ≤ a c m v + r c) → F n w ≤ F m v + 1) ∧
    (∀ n w, F n w ≤ B → ∃ D : ℕ, ∀ᶠ c in atTop, a c n w ≤ B * r c + D) := by
  classical
  let P := fun n w (k : ℕ) => B < k ∨ ∃ D : ℕ, ∀ᶠ c in atTop, a c n w ≤ k * r c + D
  have ex (n : X) (w : Y) : ∃ k, P n w k := ⟨B+1, Or.inl (Nat.lt_succ_self _)⟩
  let F := fun n w => Nat.find (ex n w)
  have ok (n : X) (w : Y) : P n w (F n w) := Nat.find_spec (ex n w)
  have least (n : X) (w : Y) {k : ℕ} (h : P n w k) : F n w ≤ k :=
    Nat.find_min' (ex n w) h
  have mono (n : X) (w : Y) (m : X) (v : Y)
      (h : ∀ᶠ c in atTop, a c n w ≤ a c m v + 1) : F n w ≤ F m v := by
    apply least
    rcases ok m v with hk | ⟨D, hd⟩
    · exact Or.inl hk
    right
    refine ⟨D+1, ?_⟩
    filter_upwards [h, hd] with c hc he
    omega
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro n w hw
    refine Nat.eq_zero_of_le_zero (least n w (Or.inr ⟨0, Eventually.of_forall ?_⟩))
    intro c
    simp [hw]
  · intro n w m v h
    exact le_antisymm (mono n w m v (h.mono fun _ h' => h'.1))
      (mono m v n w (h.mono fun _ h' => h'.2))
  · intro n w m v h
    apply least
    rcases ok m v with hk | ⟨D, hd⟩
    · exact Or.inl (by omega)
    right
    refine ⟨D, ?_⟩
    filter_upwards [h, hd] with c hc he
    rw [Nat.add_mul, one_mul]
    omega
  · intro n w hw
    rcases (ok n w).resolve_left (not_lt.mpr hw) with ⟨D, hd⟩
    refine ⟨D, ?_⟩
    filter_upwards [hd] with c hc
    exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) _)

lemma words_finite {α : Type} (S : Set α) (hS : S.Finite) (d : ℕ) :
    {w : List α | (∀ p ∈ w, p ∈ S) ∧ w.length = d}.Finite := by
  induction d with
  | zero =>
    apply (Set.finite_singleton ([] : List α)).subset
    intro w hw
    exact List.length_eq_zero_iff.mp hw.2
  | succ d ih =>
    apply (Set.Finite.image2 List.cons hS ih).subset
    rintro (_ | ⟨p, w⟩) ⟨ha, hb⟩
    · simp at hb
    · exact ⟨p, ha p (by simp), w,
        ⟨fun q hq => ha q (List.mem_cons_of_mem _ hq), Nat.succ.inj hb⟩, rfl⟩

-- No common maximizing word is required in the finite tests.
lemma large_word {α : Type} {S : Set α} (hs : S.Finite) (B : ℕ)
    (r : ℕ → ℕ) (a : ℕ → α → ℕ) (F : α → ℕ)
    (hp : ∀ w, F w ≤ B → ∃ D : ℕ, ∀ᶠ c in atTop, a c w ≤ B * r c + D)
    (hw : ∀ c, ∃ w ∈ S, B * r c + c < a c w) :
    ∃ w ∈ S, B < F w := by
  by_contra! he
  have hh : ∀ᶠ c in atTop, ∀ w ∈ S, a c w ≤ B * r c + c := by
    apply hs.eventually_all.mpr
    intro w hm
    obtain ⟨D, hD⟩ := hp w (he w hm)
    filter_upwards [hD, eventually_ge_atTop D] with c hc hdc
    exact hc.trans (Nat.add_le_add_left hdc _)
  obtain ⟨c, hc⟩ := hh.exists
  obtain ⟨w, h, hw'⟩ := hw c
  exact hw'.not_ge (hc w h)

lemma band_scores (test : H2) (B : ℕ) :
    ∃ F : ℕ → List (ℕ × ℕ) → ℕ, F 1 [] = 0 ∧
    (∀ (n : ℕ) (w : List (ℕ × ℕ)), (∀ p ∈ w, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) →
    ∀ i j k l : ℕ, i < n → j < n → k < n → l < n →
    let f := fun x => F n (x ++ w)
    F (n+1) ((n-1,n)::w) = F n w ∧ F (n+1) ((n,n-1)::w) = F n w ∧
    (i ≠ j → f [(i,j)] = F n (w ++ [(i,j)]) ∧ f [(i,j),(j,i)] = F n w) ∧
    (1 < n → f [(0,1),(0,1)] ≤ F n w + 1 ∧ F n w ≤ f [(0,1),(0,1)] + 1) ∧
    (i < j → j < k →
      f [(j,k),(i,j)] = f [(i,k),(j,k)] ∧ f [(j,k),(i,j)] = f [(i,j),(i,k)]) ∧
    (i < j → j < k → k < l →
      f [(i,j),(k,l)] = f [(k,l),(i,j)] ∧ f [(i,l),(j,k)] = f [(j,k),(i,l)])) ∧
    ∃ (n : ℕ) (w : List (ℕ × ℕ)), ((∀ p ∈ w, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) ∧
    w.length = n+1 ∧
    (∀ i < n, ∃ j < n, (fun x => w.foldl (fun a p => Equiv.swap p.1 p.2 a) x)^[j] 0 = i)) ∧ B < F n w := by
  classical
  obtain ⟨n, hn⟩ := test B
  choose r hr a hz hw ha using hn
  obtain ⟨F, zero, same, flip, cap⟩ := price_limit B r a
  refine ⟨F, zero 1 [] hz, ?_, n, ?_⟩
  · intro m v hv i j k l hi hj hk hl
    have he : ∀ᶠ c in atTop, m ≤ r c ∧ v.length ≤ r c := by
      filter_upwards [eventually_ge_atTop m, eventually_ge_atTop v.length] with c h₁ h₂
      exact ⟨h₁.trans (hr c), h₂.trans (hr c)⟩
    have h := he.mono fun c hc => ha c m v hc.1 hc.2 hv i j k l hi hj hk hl
    refine ⟨same _ _ _ _ (h.mono fun _ u => u.1), same _ _ _ _ (h.mono fun _ u => u.2.1),
      ?_, ?_, ?_, ?_⟩
    · intro hne
      have h' := h.mono fun _ u => u.2.2.1 hne
      exact ⟨same _ _ _ _ (h'.mono fun _ u => u.1), same _ _ _ _ (h'.mono fun _ u => u.2)⟩
    · intro hm
      have h' := h.mono fun _ u => u.2.2.2.1 hm
      exact ⟨flip _ _ _ _ (h'.mono fun _ u => u.1), flip _ _ _ _ (h'.mono fun _ u => u.2)⟩
    · intro hij hjk
      have h' := h.mono fun _ u => u.2.2.2.2.1 hij hjk
      exact ⟨same _ _ _ _ (h'.mono fun _ u => u.1), same _ _ _ _ (h'.mono fun _ u => u.2)⟩
    · intro hij hjk hkl
      have h' := h.mono fun _ u => u.2.2.2.2.2 hij hjk hkl
      exact ⟨same _ _ _ _ (h'.mono fun _ u => u.1), same _ _ _ _ (h'.mono fun _ u => u.2)⟩
  · let S := {w : List (ℕ × ℕ) | (∀ p ∈ w, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) ∧
    w.length = n+1 ∧
    (∀ i < n, ∃ j < n, (fun x => w.foldl (fun a p => Equiv.swap p.1 p.2 a) x)^[j] 0 = i)}
    have hs : S.Finite := by
      apply (words_finite _ ((Set.finite_Iio n).prod (Set.finite_Iio n)) (n+1)).subset
      intro w h
      exact ⟨fun p hp => ⟨(h.1 p hp).1, (h.1 p hp).2.1⟩, h.2.1⟩
    exact large_word hs B r (fun c => a c n) (F n) (cap n) hw

lemma valid_cons {α : Type} {P : α → Prop} {x : α} {v : List α}
    (hp : P x) (h : ∀ i ∈ v, P i) : ∀ i ∈ x :: v, P i := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hm
  · exact hp
  · exact h i hm

lemma valid_append {α : Type} {P : α → Prop} {x : α} {v : List α}
    (hp : P x) (h : ∀ i ∈ v, P i) : ∀ i ∈ v ++ [x], P i := by
  intro i hi
  rcases List.mem_append.mp hi with hm | hm
  · exact h i hm
  · rw [List.mem_singleton.mp hm]
    exact hp

-- A cyclic score can transport the price of a square across b a = c b.
-- The inverse d of b cancels after moving the conjugating letter.
lemma move_square {α : Type} (f : List α → ℕ) (P : α → Prop) (a b c d : α)
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (rot : ∀ p, P p → ∀ w, (∀ x ∈ w, P x) → f (p :: w) = f (w ++ [p]))
    (can : ∀ w, (∀ x ∈ w, P x) → f (b :: d :: w) = f w)
    (rel : ∀ w, (∀ x ∈ w, P x) → f (b :: a :: w) = f (c :: b :: w))
    (step : ∀ w, (∀ x ∈ w, P x) →
      f (a :: a :: w) ≤ f w + 1 ∧ f w ≤ f (a :: a :: w) + 1) :
    ∀ w, (∀ x ∈ w, P x) →
      f (c :: c :: w) ≤ f w + 1 ∧ f w ≤ f (c :: c :: w) + 1 := by
  intro w hw
  have eq : f (a :: a :: d :: (w ++ [b])) = f (c :: c :: w) := by
    have ad := valid_cons ha (valid_cons hd hw)
    have dc := valid_cons hd (valid_append hc hw)
    calc
      _ = f (b :: a :: a :: d :: w) := (rot b hb _ (valid_cons ha ad)).symm
      _ = f (c :: b :: a :: d :: w) := rel _ ad
      _ = f (b :: a :: d :: (w ++ [c])) := rot c hc _ (valid_cons hb ad)
      _ = f (c :: b :: d :: (w ++ [c])) := rel _ dc
      _ = f (b :: d :: (w ++ [c] ++ [c])) := rot c hc _ (valid_cons hb dc)
      _ = f (w ++ [c] ++ [c]) := can _ (valid_append hc (valid_append hc hw))
      _ = f (c :: (w ++ [c])) := (rot c hc _ (valid_append hc hw)).symm
      _ = f (c :: c :: w) := (rot c hc _ (valid_cons hc hw)).symm
  have base : f (d :: (w ++ [b])) = f w :=
    (rot b hb _ (valid_cons hd hw)).symm.trans (can w hw)
  have h := step _ (valid_cons hd (valid_append hb hw))
  rwa [eq, base] at h

-- Only the first two strands need a crossing test.
lemma all_bands (F : ℕ → List (ℕ × ℕ) → ℕ)
    (laws : ∀ (n : ℕ) (w : List (ℕ × ℕ)), (∀ p ∈ w, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) →
    ∀ i j k l : ℕ, i < n → j < n → k < n → l < n →
    let f := fun x => F n (x ++ w)
    F (n+1) ((n-1,n)::w) = F n w ∧ F (n+1) ((n,n-1)::w) = F n w ∧
    (i ≠ j → f [(i,j)] = F n (w ++ [(i,j)]) ∧ f [(i,j),(j,i)] = F n w) ∧
    (1 < n → f [(0,1),(0,1)] ≤ F n w + 1 ∧ F n w ≤ f [(0,1),(0,1)] + 1) ∧
    (i < j → j < k →
      f [(j,k),(i,j)] = f [(i,k),(j,k)] ∧ f [(j,k),(i,j)] = f [(i,j),(i,k)]) ∧
    (i < j → j < k → k < l →
      f [(i,j),(k,l)] = f [(k,l),(i,j)] ∧ f [(i,l),(j,k)] = f [(j,k),(i,l)])) :
    ∀ (n : ℕ) (w : List (ℕ × ℕ)), (∀ p ∈ w, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) →
    ∀ i j k l : ℕ, i < n → j < n → k < n → l < n →
    let f := fun x => F n (x ++ w)
    F (n+1) ((n-1,n)::w) = F n w ∧ F (n+1) ((n,n-1)::w) = F n w ∧
    (i ≠ j → f [(i,j)] = F n (w ++ [(i,j)]) ∧ f [(i,j),(j,i)] = F n w ∧
      f [(i,j)] ≤ f [(j,i)] + 1) ∧
    (i < j → j < k →
      f [(j,k),(i,j)] = f [(i,k),(j,k)] ∧ f [(j,k),(i,j)] = f [(i,j),(i,k)]) ∧
    (i < j → j < k → k < l →
      f [(i,j),(k,l)] = f [(k,l),(i,j)] ∧ f [(i,l),(j,k)] = f [(j,k),(i,l)]) := by
  intro n w hw i j k l hi hj hk hl
  have law := laws n w hw i j k l hi hj hk hl
  refine ⟨law.1, law.2.1, ?_, law.2.2.2.2⟩
  intro hne
  obtain ⟨cyc, can⟩ := law.2.2.1 hne
  refine ⟨cyc, can, ?_⟩
  let P := fun p : ℕ × ℕ => p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2
  let Q := fun p : ℕ × ℕ => ∀ v : List (ℕ × ℕ), (∀ x ∈ v, P x) →
    F n (p :: p :: v) ≤ F n v + 1 ∧ F n v ≤ F n (p :: p :: v) + 1
  have rot : ∀ p, P p → ∀ v, (∀ x ∈ v, P x) → F n (p :: v) = F n (v ++ [p]) := by
    intro p hp v hv
    exact ((laws n v hv p.1 p.2 i j hp.1 hp.2.1 hi hj).2.2.1 hp.2.2).1
  have inv : ∀ p, P p → ∀ v, (∀ x ∈ v, P x) → F n (p :: p.swap :: v) = F n v := by
    intro p hp v hv
    exact ((laws n v hv p.1 p.2 i j hp.1 hp.2.1 hi hj).2.2.1 hp.2.2).2
  have anchor (b : ℕ) (hb : b < n) (hb' : 0 < b) : Q (0,b) := by
    have hq : Q (0,1) := fun v hv => (laws n v hv i j k l hi hj hk hl).2.2.2.1 (by omega)
    by_cases he : b = 1
    · rwa [he]
    have hp : P (1,b) := by simp only [P]; omega
    refine move_square (F n) P (0,1) (1,b) (0,b) (b,1) (by simp only [P]; omega)
      hp (by simp only [P]; omega) (by simp only [P]; omega) rot (inv _ hp) ?_ hq
    intro v hv
    exact ((laws n v hv 0 1 b l (by omega) (by omega) hb hl).2.2.2.2.1
      (by omega) (by omega)).1
  have sq (a b : ℕ) (hab : a < b) (hb : b < n) : Q (a,b) := by
    have hq := anchor b hb (by omega)
    by_cases he : a = 0
    · rwa [he]
    have hp : P (0,a) := by simp only [P]; omega
    refine move_square (F n) P (0,b) (0,a) (a,b) (a,0) (by simp only [P]; omega)
      hp (by simp only [P]; omega) (by simp only [P]; omega) rot (inv _ hp) ?_ hq
    intro v hv
    exact ((laws n v hv 0 a b l (by omega) (by omega) hb hl).2.2.2.2.1
      (by omega) hab).2.symm
  have flip (a b : ℕ) (hab : a < b) (hb : b < n) :
      F n ((a,b)::w) ≤ F n ((b,a)::w) + 1 ∧ F n ((b,a)::w) ≤ F n ((a,b)::w) + 1 := by
    have hp : P (a,b) := by simp only [P]; omega
    have hq : P (b,a) := by simp only [P]; omega
    have hw' : ∀ x ∈ w, P x := hw
    have h := sq a b hab hb ((b,a)::w) (valid_cons hq hw')
    have e : F n ((a,b)::(a,b)::(b,a)::w) = F n ((a,b)::w) := by
      calc
        _ = F n ((a,b)::(b,a)::(w ++ [(a,b)])) := rot _ hp _ (valid_cons hp (valid_cons hq hw'))
        _ = F n (w ++ [(a,b)]) := inv _ hp _ (valid_append hp hw')
        _ = F n ((a,b)::w) := (rot _ hp _ hw').symm
    rwa [e] at h
  rcases lt_or_gt_of_ne hne with h | h
  · exact (flip i j h hj).1
  · exact (flip j i h hi).2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_285532.main := by
  intro transfer tests traces
  apply from_genus_one
  intro B
  obtain ⟨F, norm, relations, n, w, hw, high⟩ := band_scores tests B
  obtain ⟨V, zero, localV, realize⟩ := transfer F norm (all_bands F relations)
  obtain ⟨K, hk, hs, hV⟩ := realize n w hw
  obtain ⟨finite, disk⟩ := traces K hk
  have bound (m) (h : UnknotsIn K m) : B < m :=
    high.trans_le (hV ▸ trace_bound V zero localV h)
  exact minimize_counts hk hs (fun h => (Nat.not_lt_zero B) (bound 0 (disk h))) finite bound

end OMA.R_mo_285532_R1
