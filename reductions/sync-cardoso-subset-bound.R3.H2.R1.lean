import OMAReductions.R_sync_cardoso_subset_bound_R3
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

-- Reduction sync-cardoso-subset-bound.R3.H2.R1 of step sync-cardoso-subset-bound.R3.H2
-- Credit: @winsid96

/-!
# Synchronizing a subset by fitting a gap

Cardoso's conjecture is Conjecture 9 of https://arxiv.org/abs/2608.24245.
The parent is #385130. For a cycle with a specified elementary collapse
see cyclic in sync-cardoso-subset-bound.R1.H2.R1 (LTS Wiki 4358744).
Here the collapsing letters can be arbitrary subject to the arc condition.
The theorem arc_bound covers every nonempty subset, including the full set.

A fiber is the set of all states that a word sends to one target.
Suppose a letter cycles the states and the complement of each nonsingleton
fiber is an arc in that order. A shortest word reaching a fiber of
size at least h has at most n(h−2) nonempty proper suffixes. Their fibers
are distinct arcs of sizes 2 through h−1.

Put r = floor((n−1)/s). A gap of r+1 states outside S lets us stop at
h = n−r−1 and rotate into position. Otherwise at least n−rs gaps of
length r start in one turn. They are spaced at least r+1 apart, so we
can reach one from any position in at most r(s(r+1)−n+1) steps.
With h = n−r this gives exactly Cardoso's bound.

For both remaining cases let D denote the desired length bound. For
every prefix budget b, some fixed target must have at least D−b distinct
nonsingleton fibers into which S cannot be mapped within b letters.
The same target works for all b.
-/

namespace OMA.R_sync_cardoso_subset_bound_R3_H2_R1
open OMA.S_sync_cardoso_subset_bound Finset

variable {n k : ℕ}

private lemma act_append (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := List.foldl_append

/-- Pack a block of r+1 consecutive indices at each good starting point.
The last block may extend r positions beyond the end of the list. -/
lemma gap_bound (n s r : ℕ) (hr : r*s < n) (hn : n ≤ s*(r+1))
    (G : Finset ℕ) (hg : G ⊆ range n) (hc : n ≤ G.card + r*s)
    (sep : ∀ i ∈ G, ∀ j ∈ G, i < j → i+r < j) :
    ∃ i ∈ G, i ≤ r * (s*(r+1) - n + 1) := by
  have hne : G.Nonempty := card_pos.mp (by omega)
  let m := G.min' hne
  have hm : m ∈ G := G.min'_mem hne
  have hm' := mem_range.mp (hg hm)
  have count : (G ×ˢ range (r+1)).card ≤ (Ico m (n+r)).card := by
    apply card_le_card_of_injOn fun p => p.1 + p.2
    · intro ⟨i,j⟩ hij
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      have hmj : m ≤ i := G.min'_le _ hi
      have h₁ : i < n := mem_range.mp (hg hi)
      have h₂ : j < r+1 := mem_range.mp hj
      exact mem_Ico.mpr (show m ≤ i+j ∧ i+j < n+r by omega)
    · intro ⟨i,j⟩ hij ⟨x,y⟩ hxy he
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have h₁ : j < r+1 := mem_range.mp hj
      have h₂ : y < r+1 := mem_range.mp hy
      change i+j = x+y at he
      rcases lt_trichotomy i x with h | h | h
      · have := sep i hi x hx h
        omega
      · exact Prod.ext h (show j = y by omega)
      · have := sep x hx i hi h
        omega
  rw [card_product, card_range, Nat.card_Ico] at count
  have low := Nat.mul_le_mul_right (r+1) (show n - r*s ≤ G.card by omega)
  have ident : (n-r*s)*(r+1) + r*(s*(r+1)-n+1) = n+r := by
    have eq₁ : n = (n-r*s) + r*s := (Nat.sub_add_cancel hr.le).symm
    have eq₂ : s*(r+1)-n+n = s*(r+1) := Nat.sub_add_cancel hn
    nlinarith only [congrArg (fun x => x * (r+1)) eq₁, congrArg (fun x => r*x) eq₂]
  exact ⟨m, hm, by omega⟩

lemma arc_budget (n s r : ℕ) (hs : s ≤ n) (hr : r*s < n) (hn : n ≤ s*(r+1))
    (h : r+2 ≤ n) :
    1 + (n-r-2)*n + r*(s*(r+1)-n+1) + r*(2*n-s*(r+1)-1) = (n-1)^2 := by
  have h₃ : s*(r+1) = r*s + s := by ring
  have eq₁ : n-r-2 + r + 2 = n := by omega
  have eq₂ : s*(r+1)-n+1 + (2*n-s*(r+1)-1) = n := by omega
  have eq₃ : (n-1)^2 + 2*n = n^2 + 1 := by
    have h₄ : n-1+1 = n := by omega
    nlinarith only [h₄, congrArg (fun x : ℕ => x^2) h₄]
  nlinarith only [eq₃, congrArg (fun x => x*n) eq₁, congrArg (fun x => r*x) eq₂]

private lemma slide (δ : Aut n k) (a : Fin k) (f : ℕ → Fin n)
    (step : ∀ i, δ (f (i+1)) a = f i) (t i : ℕ) :
    act δ (List.replicate i a) (f (t+i)) = f t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, Nat.add_succ]
    change act δ (List.replicate i a) (δ (f (t+i+1)) a) = f t
    rw [step, ih]

private lemma cyclic_index (δ : Aut n k)
    (a : Fin k) (f : ℕ → Fin n)
    (step : ∀ i, δ (f (i+1)) a = f i)
    (uniq : ∀ i j, i < n → j < n → f i = f j → i = j)
    (b : ℕ) :
    (∀ i j, i < n → j < n → f (b+i) = f (b+j) → i = j) ∧
    ∀ x, ∃ i < n, f (b+i) = x := by
  have hin (i j : ℕ) (hi : i < n) (hj : j < n) (he : f (b+i) = f (b+j)) : i = j := by
    apply uniq i j hi hj
    rw [← slide δ a f step i b, ← slide δ a f step j b, Nat.add_comm i b,
        Nat.add_comm j b, he]
  refine ⟨hin, ?_⟩
  have all : (range n).image (fun i => f (b+i)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_iff.mpr (show Set.InjOn (fun i => f (b+i)) ↑(range n) from
      fun _ hi _ hj => hin _ _ (mem_range.mp hi) (mem_range.mp hj)), card_range, card_fin]
  intro x
  obtain ⟨i,hi,he⟩ := mem_image.mp (all.symm ▸ mem_univ x :
    x ∈ (range n).image (fun i => f (b+i)))
  exact ⟨i, mem_range.mp hi, he⟩

/-- Any start with a point of S in its next r places can be charged
to the offset of that point and the point itself. -/
lemma short_gap (δ : Aut n k)
    (a : Fin k) (f : ℕ → Fin n)
    (step : ∀ i, δ (f (i+1)) a = f i)
    (uniq : ∀ i j, i < n → j < n → f i = f j → i = j)
    (S : Finset (Fin n)) (r : ℕ) (hr : r*S.card < n) (hn : n ≤ S.card*(r+1))
    (no : ¬∃ t, ∀ j < r+1, f (t+j) ∉ S) (b : ℕ) :
    ∃ i ≤ r*(S.card*(r+1)-n+1), ∀ j < r, f (b+i+j) ∉ S := by
  classical
  let G := (range n).filter fun i => ∀ j < r, f (b+i+j) ∉ S
  have hg : G ⊆ range n := filter_subset _ _
  let B := range n \ G
  have bad (i : ℕ) : ∃ j, i ∈ B → j < r ∧ f (b+i+j) ∈ S := by
    by_cases hi : i ∈ B
    · obtain ⟨hm,hg'⟩ := mem_sdiff.mp hi
      have h : ¬∀ j < r, f (b+i+j) ∉ S := fun H => hg' (mem_filter.mpr ⟨hm,H⟩)
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose J hJ using bad
  have count : B.card ≤ (range r ×ˢ S).card := by
    apply card_le_card_of_injOn fun i => (J i, f (b+i+J i))
    · intro i hi
      exact mem_product.mpr ⟨mem_range.mpr (hJ i hi).1, (hJ i hi).2⟩
    · intro i hi j hj he
      have he₁ : J i = J j := congrArg Prod.fst he
      have he₂ : f (b+i+J i) = f (b+j+J j) := congrArg Prod.snd he
      apply (cyclic_index δ a f step uniq (b+J j)).1 _ _
        (mem_range.mp (mem_sdiff.mp hi).1) (mem_range.mp (mem_sdiff.mp hj).1)
      rwa [he₁, Nat.add_right_comm b i, Nat.add_right_comm b j] at he₂
  have hc : n ≤ G.card + r*S.card := by
    unfold B at count
    rw [card_sdiff_of_subset hg, card_product, card_range, card_range] at count
    omega
  have sep (i : ℕ) (hi : i ∈ G) (j : ℕ) (hj : j ∈ G) (h : i < j) : i+r < j := by
    by_contra! hle
    apply no
    refine ⟨b+i, fun t ht => ?_⟩
    by_cases htr : t < r
    · exact (mem_filter.mp hi).2 t htr
    · have eq : b+i+t = b+j+(i+r-j) := by omega
      rw [eq]
      exact (mem_filter.mp hj).2 _ (by omega)
  obtain ⟨i,hi,le⟩ := gap_bound n S.card r hr hn G hg hc sep
  exact ⟨i, le, (mem_filter.mp hi).2⟩

/-- Stop at the first word attaining a monotone target on one fiber.
After discarding b initial cuts, all the remaining suffix fibers avoid
the target even after prepending any word of length at most b. -/
lemma suffix_count (δ : Aut n k) (hr : ∃ w, Reset δ w)
    (P : Finset (Fin n) → Prop) (mono : ∀ A B, A ⊆ B → P A → P B)
    (large : ∀ A, P A → 2 ≤ A.card) (top : P univ) :
    ∃ (w : List (Fin k)) (q : Fin n), P (univ.filter fun p => act δ w p = q) ∧
      ∀ b : ℕ, ∃ F : Finset (Finset (Fin n)), w.length ≤ b+1+F.card ∧
        ∀ T ∈ F, 2 ≤ T.card ∧ (∃ v, T = univ.filter fun p => act δ v p = q) ∧
          ∀ u : List (Fin k), u.length ≤ b →
            ¬P (univ.filter fun p => act δ u p ∈ T) := by
  classical
  let B (v : List (Fin k)) (x : Fin n) := univ.filter fun p => act δ v p = x
  have ex : ∃ d, ∃ (w : List (Fin k)) (q : Fin n), w.length = d ∧ P (B w q) := by
    obtain ⟨w,q,hq⟩ := hr
    exact ⟨_, w, q, rfl, by simpa [B, hq] using top⟩
  obtain ⟨w,q,hw,good⟩ := Nat.find_spec ex
  have short (u : List (Fin k)) (x : Fin n) (h : u.length < w.length) : ¬P (B u x) :=
    fun hx => Nat.find_min ex (h.trans_eq hw) ⟨u,x,rfl,hx⟩
  let V (i : ℕ) := B (w.drop i) q
  have take (i : ℕ) (p : Fin n) (hp : p ∈ B w q) : act δ (w.take i) p ∈ V i := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← act_append, List.take_append_drop]
    exact (mem_filter.mp hp).2
  have early (i : ℕ) (hi : i < w.length) (u : List (Fin k)) (hu : u.length < i) :
      ¬P (univ.filter fun p => act δ u p ∈ V i) := by
    have he : (univ.filter fun p => act δ u p ∈ V i) = B (u ++ w.drop i) q := by
      ext p
      simp only [V, B, mem_filter, mem_univ, true_and, act_append]
    rw [he]
    apply short
    rw [List.length_append, List.length_drop]
    omega
  have two (i : ℕ) (hi : i < w.length) : 2 ≤ (V i).card := by
    by_contra! h
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (B w q).card from
      lt_of_lt_of_le (by decide) (large _ good))
    apply short (w.take i) (act δ (w.take i) p) (by rw [List.length_take]; omega)
    refine mono _ _ ?_ good
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, card_le_one.mp (by omega) _ (take i x hx) _ (take i p hp)⟩
  have distinct (i j : ℕ) (hij : i < j) (hj : j < w.length) : V i ≠ V j := by
    intro he
    apply early j hj (w.take i) (by rw [List.length_take]; omega)
    refine mono _ _ ?_ good
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, he ▸ take i p hp⟩
  refine ⟨w,q,good,fun b => ?_⟩
  let I := Ico (b+1) w.length
  refine ⟨I.image V, ?_, ?_⟩
  · have inj : Set.InjOn V ↑I := by
      intro i hi j hj he
      rcases lt_trichotomy i j with h | h | h
      · exact (distinct i j h (mem_Ico.mp hj).2 he).elim
      · exact h
      · exact (distinct j i h (mem_Ico.mp hi).2 he.symm).elim
    rw [card_image_iff.mpr inj, show I.card = w.length - (b+1) from Nat.card_Ico _ _]
    omega
  · intro T hT
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hT
    obtain ⟨hb,hi'⟩ := mem_Ico.mp hi
    exact ⟨two i hi', ⟨w.drop i,rfl⟩, fun u hu => early i hi' u (by omega)⟩

/-- There are at most n choices of start for each possible size
of a proper suffix fiber. -/
lemma reach_size (δ : Aut n k) (hr : ∃ w, Reset δ w) (f : ℕ → Fin n)
    (arcs : ∀ (v : List (Fin k)) (q : Fin n),
      let T := univ.filter fun p => act δ v p = q
      2 ≤ T.card → ∃ b < n, ∀ p, p ∉ T ↔ ∃ j < n-T.card, p = f (b+j))
    (h : ℕ) (hh : 2 ≤ h) (hn : h ≤ n) :
    ∃ (v : List (Fin k)) (q : Fin n), v.length ≤ 1+(h-2)*n ∧
      h ≤ (univ.filter fun p => act δ v p = q).card := by
  classical
  obtain ⟨v,q,hv,hF⟩ := suffix_count δ hr (fun T => h ≤ T.card)
    (fun _ _ hsub he => he.trans (card_le_card hsub))
    (fun _ he => hh.trans he) (by simpa using hn)
  obtain ⟨F, le, spec⟩ := hF 0
  have repr (T : Finset (Fin n)) :
      ∃ b : ℕ, T ∈ F → 2 ≤ T.card ∧ T.card < h ∧ b < n ∧
        ∀ p, p ∉ T ↔ ∃ j < n-T.card, p = f (b+j) := by
    by_cases ht : T ∈ F
    · obtain ⟨htwo, ⟨u,hu⟩, small⟩ := spec T ht
      have hlt : T.card < h := by
        have he : (univ.filter fun p => act δ [] p ∈ T) = T := by
          ext p
          simp only [mem_filter, mem_univ, true_and]
          exact Iff.rfl
        have hno := small [] le_rfl
        rw [he] at hno
        exact lt_of_not_ge hno
      subst T
      obtain ⟨b,hb,he⟩ := arcs u q htwo
      exact ⟨b,fun _ => ⟨htwo,hlt,hb,he⟩⟩
    · exact ⟨0,fun h' => (ht h').elim⟩
  choose B hB using repr
  have count : F.card ≤ (Ico 2 h ×ˢ range n).card := by
    apply card_le_card_of_injOn fun T => (T.card, B T)
    · intro T ht
      obtain ⟨htwo,hlt,hb,_⟩ := hB T ht
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨htwo,hlt⟩, mem_range.mpr hb⟩
    · intro T ht U hu he
      have h₁ : T.card = U.card := congrArg Prod.fst he
      have h₂ : B T = B U := congrArg Prod.snd he
      ext p
      apply not_iff_not.mp
      rw [(hB T ht).2.2.2 p, (hB U hu).2.2.2 p, h₁, h₂]
  rw [card_product, Nat.card_Ico, card_range] at count
  exact ⟨v,q, by omega, hv⟩

/-- Rotate a fiber's omitted arc into a gap of S. A full extra unit
of gap length buys a full turn in the word budget. -/
private lemma fit_gap (δ : Aut n k)
    (a : Fin k) (f : ℕ → Fin n) (inj : Function.Injective fun x => δ x a)
    (step : ∀ i, δ (f (i+1)) a = f i)
    (arcs : ∀ (v : List (Fin k)) (q : Fin n),
      let T := univ.filter fun p => act δ v p = q
      2 ≤ T.card → ∃ b < n, ∀ p, p ∉ T ↔ ∃ j < n-T.card, p = f (b+j))
    (hr : ∃ w, Reset δ w) (S : Finset (Fin n)) (d L : ℕ) (hd : d+2 ≤ n)
    (gap : ∀ b : ℕ, ∃ i ≤ L, ∀ j < d, f (b+i+j) ∉ S) :
    ∃ w : List (Fin k), w.length ≤ 1+(n-d-2)*n + L ∧ ∃ q, ∀ p ∈ S, act δ w p = q := by
  obtain ⟨v,q,hv,ht⟩ := reach_size δ hr f arcs (n-d) (by omega) (by omega)
  obtain ⟨b,_,omitted⟩ := arcs v q (le_trans (by omega) ht)
  obtain ⟨i,hi,free⟩ := gap b
  let u := List.replicate i a
  refine ⟨u ++ v, by rw [List.length_append]; unfold u; rw [List.length_replicate]; omega,
    q, fun p hp => ?_⟩
  rw [act_append]
  by_contra h
  obtain ⟨j,hj,he⟩ := (omitted (act δ u p)).mp (fun hm => h (mem_filter.mp hm).2)
  have injWord (t : ℕ) : Function.Injective (act δ (List.replicate t a)) := by
    induction t with
    | zero => exact fun _ _ he => he
    | succ t ih =>
      rw [List.replicate_succ]
      exact fun _ _ he => inj (ih he)
  have same : p = f (b+i+j) := by
    apply injWord i
    rw [Nat.add_right_comm b i j, slide δ a f step]
    exact he
  exact free j (by omega) (same ▸ hp)

/-- The exact bound for cyclically ordered automata with a cycle
letter and interval complements of nonsingleton word fibers. -/
theorem arc_bound (δ : Aut n k) (hr : ∃ w, Reset δ w)
    (a : Fin k) (f : ℕ → Fin n) (inj : Function.Injective fun x => δ x a)
    (step : ∀ i, δ (f (i+1)) a = f i)
    (uniq : ∀ i j, i < n → j < n → f i = f j → i = j)
    (arcs : ∀ (v : List (Fin k)) (q : Fin n),
      let T := univ.filter fun p => act δ v p = q
      2 ≤ T.card → ∃ b < n, ∀ p, p ∉ T ↔ ∃ j < n-T.card, p = f (b+j))
    (S : Finset (Fin n)) (hne : S.Nonempty) :
    let s := S.card
    let r := ceilDiv (n-s) s
    ∃ w : List (Fin k), w.length + r*(2*n-s*ceilDiv n s-1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q := by
  have hs : 0 < S.card := card_pos.mpr hne
  have hsize : S.card ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin n)
  dsimp only
  by_cases one : S.card = 1
  · obtain ⟨x,hx⟩ := card_eq_one.mp one
    refine ⟨[], ?_, x, ?_⟩
    · rw [one, show ceilDiv (n-1) 1 = n-1 by unfold ceilDiv; omega,
        show ceilDiv n 1 = n by unfold ceilDiv; omega, Nat.one_mul,
        show 2*n-n-1 = n-1 by omega, pow_two, List.length_nil, Nat.zero_add]
    · intro p hp
      have : p = x := mem_singleton.mp (hx ▸ hp)
      exact this
  by_cases tiny : S.card = 2 ∧ n ≤ 3
  · obtain ⟨w,hw,hq⟩ := OMA.R_sync_cardoso_subset_bound_R3.pair_bound δ hr S tiny.1
    refine ⟨w, ?_, hq⟩
    rw [tiny.1]
    rcases (show n = 2 ∨ n = 3 by omega) with hn | hn
    · rw [hn] at hw ⊢
      exact le_trans (show w.length + 0 ≤ 1 by omega) (by decide)
    · rw [hn] at hw ⊢
      exact le_trans (show w.length + 1 ≤ 4 by omega) (by decide)
  obtain ⟨ce₁,ce₂⟩ := OMA.R_sync_cardoso_subset_bound_R3.pen_ceils
    (show 1 ≤ S.card by omega) (show S.card ≤ n by omega)
  rw [ce₁,ce₂]
  let r := (n-1)/S.card
  have low : r*S.card < n := lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  have high : n ≤ S.card*(r+1) := by
    have h : n-1 < r*S.card + S.card := Nat.lt_div_mul_add (by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm S.card r]
    omega
  have enough : r+3 ≤ n := by
    by_cases pair : S.card = 2
    · have := Nat.mul_le_mul_left r (show 2 ≤ S.card by omega)
      omega
    · have := Nat.mul_le_mul_left r (show 3 ≤ S.card by omega)
      omega
  have price := arc_budget n S.card r hsize low high (by omega)
  by_cases long : ∃ t, ∀ j < r+1, f (t+j) ∉ S
  · obtain ⟨t,ht⟩ := long
    have gap (b : ℕ) : ∃ i ≤ n-1, ∀ j < r+1, f (b+i+j) ∉ S := by
      obtain ⟨i,hi,he⟩ := (cyclic_index δ a f step uniq b).2 (f t)
      have move (j : ℕ) : f (b+i+j) = f (t+j) := by
        induction j with
        | zero => exact he
        | succ j ih =>
          exact inj ((step (b+i+j)).trans (ih.trans (step (t+j)).symm))
      exact ⟨i, by omega, fun j hj => by rw [move]; exact ht j hj⟩
    obtain ⟨w,hw,hq⟩ := fit_gap δ a f inj step arcs hr S (r+1) (n-1) (by omega) gap
    have he : (n-r-2)*n = (n-(r+1)-2)*n+n := by
      rw [show n-r-2 = (n-(r+1)-2)+1 by omega, Nat.succ_mul]
    refine ⟨w, ?_, hq⟩
    change w.length + r*(2*n-S.card*(r+1)-1) ≤ (n-1)^2
    omega
  · obtain ⟨w,hw,hq⟩ := fit_gap δ a f inj step arcs hr S r _
      (by omega) (short_gap δ a f step uniq S r low high long)
    refine ⟨w, ?_, hq⟩
    exact (Nat.add_le_add_right hw _).trans_eq price

/-- No letter cycles all states. At a common target q there must be
many distinct fibers missing every image by a short prefix. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    (∀ p q, ∃ w, act δ w p = q) →
    ∀ S : Finset (Fin n), 3 ≤ S.card → 2*S.card < n →
    let s := S.card
    let r := ceilDiv (n-s) s
    (∀ u : List (Fin k), (S.image (act δ u)).card < s →
      (s - (S.image (act δ u)).card) * (r * (r+1)) < u.length) →
    (¬∃ (a : Fin k) (f : ℕ → Fin n),
      Function.Injective (fun x => δ x a) ∧ (∀ i, δ (f (i+1)) a = f i) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j)) →
    (∃ q : Fin n, ∀ b : ℕ, ∃ F : Finset (Finset (Fin n)),
      (n-1)^2 < b+1+F.card + r*(2*n-s*ceilDiv n s-1) ∧
      ∀ T ∈ F, 2 ≤ T.card ∧ (∃ v, T = univ.filter fun p => act δ v p = q) ∧
        ∀ u : List (Fin k), u.length ≤ b → ∃ p ∈ S, act δ u p ∉ T) →
    ∃ w : List (Fin k), w.length + r*(2*n-s*ceilDiv n s-1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q

/-- There is a cycle letter, but a nonsingleton word fiber has
a complement which is not an arc. The same count is required. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    (∀ p q, ∃ w, act δ w p = q) →
    ∀ S : Finset (Fin n), 3 ≤ S.card → 2*S.card < n →
    let s := S.card
    let r := ceilDiv (n-s) s
    (∀ u : List (Fin k), (S.image (act δ u)).card < s →
      (s - (S.image (act δ u)).card) * (r * (r+1)) < u.length) →
    (∃ (a : Fin k) (f : ℕ → Fin n),
      Function.Injective (fun x => δ x a) ∧ (∀ i, δ (f (i+1)) a = f i) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧
      ∃ (v : List (Fin k)) (q : Fin n),
        let T := univ.filter fun p => act δ v p = q
        2 ≤ T.card ∧ ¬∃ b < n, ∀ p, p ∉ T ↔ ∃ j < n-T.card, p = f (b+j)) →
    (∃ q : Fin n, ∀ b : ℕ, ∃ F : Finset (Finset (Fin n)),
      (n-1)^2 < b+1+F.card + r*(2*n-s*ceilDiv n s-1) ∧
      ∀ T ∈ F, 2 ≤ T.card ∧ (∃ v, T = univ.filter fun p => act δ v p = q) ∧
        ∀ u : List (Fin k), u.length ≤ b → ∃ p ∈ S, act δ u p ∉ T) →
    ∃ w : List (Fin k), w.length + r*(2*n-s*ceilDiv n s-1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q

theorem main : H1 → H2 → OMA.R_sync_cardoso_subset_bound_R3.H2 := by
  intro h₁ h₂ n k δ hr hc S hs hsmall s r slow
  by_contra fail
  have many :
    (∃ q : Fin n, ∀ b : ℕ, ∃ F : Finset (Finset (Fin n)),
      (n-1)^2 < b+1+F.card + r*(2*n-s*ceilDiv n s-1) ∧
      ∀ T ∈ F, 2 ≤ T.card ∧ (∃ v, T = univ.filter fun p => act δ v p = q) ∧
        ∀ u : List (Fin k), u.length ≤ b → ∃ p ∈ S, act δ u p ∉ T) := by
    obtain ⟨w,q,good,suffix⟩ := suffix_count δ hr (fun T => S ⊆ T)
      (fun _ _ hsub h => h.trans hsub)
      (fun _ h => le_trans (by omega) (card_le_card h)) (subset_univ S)
    have cost : (n-1)^2 < w.length + r*(2*n-s*ceilDiv n s-1) := by
      apply lt_of_not_ge
      intro h
      exact fail ⟨w,h,q,fun p hp => (mem_filter.mp (good hp)).2⟩
    refine ⟨q,fun b => ?_⟩
    obtain ⟨F,le,hF⟩ := suffix b
    refine ⟨F, cost.trans_le (Nat.add_le_add_right le _), ?_⟩
    intro T ht
    obtain ⟨htwo,repr,avoid⟩ := hF T ht
    refine ⟨htwo,repr,fun u hu => ?_⟩
    by_contra! hit
    exact avoid u hu (fun p hp => mem_filter.mpr ⟨mem_univ _,hit p hp⟩)
  by_cases cycle : ∃ (a : Fin k) (f : ℕ → Fin n),
      Function.Injective (fun x => δ x a) ∧ (∀ i, δ (f (i+1)) a = f i) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j)
  · obtain ⟨a,f,inj,step,uniq⟩ := cycle
    have bad : ∃ (v : List (Fin k)) (q : Fin n),
        let T := univ.filter fun p => act δ v p = q
        2 ≤ T.card ∧ ¬∃ b < n, ∀ p, p ∉ T ↔ ∃ j < n-T.card, p = f (b+j) := by
      by_contra all
      apply fail
      refine arc_bound δ hr a f inj step uniq ?_ S (card_pos.mp (by omega))
      intro v q T ht
      by_contra no
      exact all ⟨v,q,ht,no⟩
    exact fail (h₂ n k δ hr hc S hs hsmall slow ⟨a,f,inj,step,uniq,bad⟩ many)
  · exact fail (h₁ n k δ hr hc S hs hsmall slow cycle many)

end OMA.R_sync_cardoso_subset_bound_R3_H2_R1
