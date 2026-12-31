import OMAReductions.R_sync_aperiodic_strong_n_1_R2_H2_R1_H1_R1

-- Reduction sync-aperiodic-strong-n-1.R2.H2.R1.H1.R1.H1.R1 of step sync-aperiodic-strong-n-1.R2.H2.R1.H1.R1.H1
-- Credit: @PythonProgrammer77, @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/398260

/-!
# Reset to a chosen state with one possible exception

At each cut keep the chosen state r synchronized whenever it can be entered
from outside. It can be forgotten after that. On reaching the full state set,
the word sends every state other than r to r. Aperiodicity then sends r to r
as well. Thus if no short word exists, every r has a proper obstructing set.

Based on the protected-set construction of @winsid96 in #398260.
-/

namespace OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1_H1_R1_H1_R1
open OMA.S_sync_aperiodic_strong_n_1 Finset
open OMA.R_sync_aperiodic_strong_n_1_R2 (no_swap act_append)
/-- Exactly two states moved by the reserve. Each one must interfere
with a move from a fixed point that cannot be made in isolation. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ (u : List (Fin k)), 4 * u.length < n → ∀ p q r, ∃ x,
      act δ u x ≠ p ∧ act δ u x ≠ q ∧ act δ u x ≠ r) →
    k ≤ 2 * (n - 1) →
    (∀ a, ∃ p q, ∀ w, act δ w p = q → a ∈ w) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
      ∀ a x, x ∉ S → δ x a ∈ S → ∃ y ∈ S, δ y a ∉ S) →
    (∀ a x, δ (δ x a) a = δ x a) →
    (∀ a : Fin k, ∃ b, b ≠ a ∧ ∃ x y, x ≠ y ∧ δ x b ≠ x ∧ δ y b ≠ y) →
    ∀ a : Fin k, (∀ S : Finset (Fin n), S.Nonempty → (∃ x, x ∉ S) →
      ∃ (x : Fin n) (b : Fin k), x ∉ S ∧ δ x b ∈ S ∧
        ∀ y ∈ S, (δ y a = y ∨ ∃ z ∉ S, ∃ c, δ z c = y) → δ y b = y) →
    (∃ w : List (Fin k), w.length = n ∧ Reset δ w) →
    (∀ (T : Finset (Fin n)), T.Nonempty → ∀ (u : List (Fin k)) (r : Fin n),
      (∀ x ∈ T, (δ x a = x ∨ ∃ z ∉ T, ∃ c, δ z c = x) → act δ u x = r) →
      T.card ≤ u.length + 1) →
    (∀ y, δ y a ≠ y →
      ∃ p q, p ≠ y ∧ q ≠ y ∧ p ≠ q ∧ (∃ b, δ p b = y) ∧ (∃ c, δ q c = y) ∧
      ((∀ z b, z ≠ y → δ z b = y → z = p ∨ z = q) → ∀ b, δ p b ≠ δ q b)) →
    (∀ r, ∃ (S : Finset (Fin n)) (w : List (Fin k)) (x y : Fin n) (b : Fin k),
      r ∈ S ∧ w.length < S.card ∧
      (∀ t ∈ S, (t ≠ r ∨ ∃ z ∉ S, ∃ c, δ z c = r) → act δ w t = r) ∧
      (act δ w r = r ∨ (act δ w r ∉ S ∧
        ∀ u, act δ u r = r → act δ u (act δ w r) ∈ S → act δ u (act δ w r) = r)) ∧
      x ∉ S ∧ δ x b ∈ S ∧ y ∈ S ∧ y ≠ r ∧ δ y a ≠ y ∧
      (∀ z c, δ z c = y → z ∈ S) ∧ δ y b ≠ y ∧ act δ w (δ y b) ≠ r ∧
      (∀ z ∉ S, ∀ c, δ z c ∈ S →
        ((∃ t ∉ S, ∃ d, δ t d = r) → δ r c = r) →
        ∃ t ∈ S, t ≠ r ∧ δ t c ≠ t ∧ act δ w (δ t c) ≠ r)) →
    (∃ p q, δ p a ≠ p ∧ δ q a ≠ q ∧ p ≠ q ∧
      ∀ z, δ z a ≠ z → z = p ∨ z = q) →
    (∀ r, δ r a ≠ r → ∃ (x y : Fin n) (b : Fin k), y ≠ r ∧ δ y a ≠ y ∧ δ x a = x ∧
      δ x b ≠ x ∧ δ y b ≠ y ∧ (∀ c, δ x c ≠ y) ∧
      (∀ c, δ x c = δ x b → ∃ t, t ≠ x ∧ δ t c ≠ t)) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

/-- At least three states moved by the reserve. Every root has a
blocking cut, and all the protected-set cardinality inequalities hold. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ (u : List (Fin k)), 4 * u.length < n → ∀ p q r, ∃ x,
      act δ u x ≠ p ∧ act δ u x ≠ q ∧ act δ u x ≠ r) →
    k ≤ 2 * (n - 1) →
    (∀ a, ∃ p q, ∀ w, act δ w p = q → a ∈ w) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
      ∀ a x, x ∉ S → δ x a ∈ S → ∃ y ∈ S, δ y a ∉ S) →
    (∀ a x, δ (δ x a) a = δ x a) →
    (∀ a : Fin k, ∃ b, b ≠ a ∧ ∃ x y, x ≠ y ∧ δ x b ≠ x ∧ δ y b ≠ y) →
    ∀ a : Fin k, (∀ S : Finset (Fin n), S.Nonempty → (∃ x, x ∉ S) →
      ∃ (x : Fin n) (b : Fin k), x ∉ S ∧ δ x b ∈ S ∧
        ∀ y ∈ S, (δ y a = y ∨ ∃ z ∉ S, ∃ c, δ z c = y) → δ y b = y) →
    (∃ w : List (Fin k), w.length = n ∧ Reset δ w) →
    (∀ (T : Finset (Fin n)), T.Nonempty → ∀ (u : List (Fin k)) (r : Fin n),
      (∀ x ∈ T, (δ x a = x ∨ ∃ z ∉ T, ∃ c, δ z c = x) → act δ u x = r) →
      T.card ≤ u.length + 1) →
    (∀ y, δ y a ≠ y →
      ∃ p q, p ≠ y ∧ q ≠ y ∧ p ≠ q ∧ (∃ b, δ p b = y) ∧ (∃ c, δ q c = y) ∧
      ((∀ z b, z ≠ y → δ z b = y → z = p ∨ z = q) → ∀ b, δ p b ≠ δ q b)) →
    (∀ r, ∃ (S : Finset (Fin n)) (w : List (Fin k)) (x y : Fin n) (b : Fin k),
      r ∈ S ∧ w.length < S.card ∧
      (∀ t ∈ S, (t ≠ r ∨ ∃ z ∉ S, ∃ c, δ z c = r) → act δ w t = r) ∧
      (act δ w r = r ∨ (act δ w r ∉ S ∧
        ∀ u, act δ u r = r → act δ u (act δ w r) ∈ S → act δ u (act δ w r) = r)) ∧
      x ∉ S ∧ δ x b ∈ S ∧ y ∈ S ∧ y ≠ r ∧ δ y a ≠ y ∧
      (∀ z c, δ z c = y → z ∈ S) ∧ δ y b ≠ y ∧ act δ w (δ y b) ≠ r ∧
      (∀ z ∉ S, ∀ c, δ z c ∈ S →
        ((∃ t ∉ S, ∃ d, δ t d = r) → δ r c = r) →
        ∃ t ∈ S, t ≠ r ∧ δ t c ≠ t ∧ act δ w (δ t c) ≠ r)) →
    (∃ p q z, δ p a ≠ p ∧ δ q a ≠ q ∧ δ z a ≠ z ∧
      p ≠ q ∧ p ≠ z ∧ q ≠ z) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

variable {n k : ℕ} {δ : Aut n k}

/-- A partial reset may ignore the root only when there are no more
incoming edges to it. Any letter entering the maximal set and protecting
the root must displace a different state from the fiber. -/
theorem obstruct (ha : Aperiodic δ)
    (bad : ∀ w, Reset δ w → n ≤ w.length) (r : Fin n) :
    ∃ (S : Finset (Fin n)) (w : List (Fin k)),
      r ∈ S ∧ (∃ x, x ∉ S) ∧ w.length < S.card ∧
      (∀ y ∈ S, (y ≠ r ∨ ∃ z ∉ S, ∃ c, δ z c = r) → act δ w y = r) ∧
      (act δ w r = r ∨ (act δ w r ∉ S ∧
        ∀ u, act δ u r = r → act δ u (act δ w r) ∈ S → act δ u (act δ w r) = r)) ∧
      ∀ x ∉ S, ∀ b, δ x b ∈ S →
        ((∃ z ∉ S, ∃ c, δ z c = r) → δ r b = r) →
        ∃ y ∈ S, y ≠ r ∧ δ y b ≠ y ∧ act δ w (δ y b) ≠ r := by
  classical
  let family := univ.filter fun S : Finset (Fin n) =>
    r ∈ S ∧ ∃ w : List (Fin k), w.length < S.card ∧
      ∀ y ∈ S, (y ≠ r ∨ ∃ z ∉ S, ∃ c, δ z c = r) → act δ w y = r
  have init : {r} ∈ family := by
    refine mem_filter.mpr ⟨mem_univ _, mem_singleton_self _, [], by simp, ?_⟩
    intro y hy _
    exact mem_singleton.mp hy
  obtain ⟨S, hs, hi⟩ := exists_max_image family card ⟨_, init⟩
  obtain ⟨hr, w, short, good⟩ := (mem_filter.mp hs).2
  have alt : act δ w r = r ∨ (act δ w r ∉ S ∧
      ∀ u, act δ u r = r → act δ u (act δ w r) ∈ S → act δ u (act δ w r) = r) := by
    by_cases he : act δ w r = r
    · exact Or.inl he
    have away : act δ w r ∉ S := by
      intro inside
      exact he (no_swap ha w _ _ rfl (good _ inside (Or.inl he))).symm
    refine Or.inr ⟨away, ?_⟩
    intro u fix inside
    by_contra ne
    have e : r = act δ w r := by
      apply no_swap ha (u ++ w)
      · rw [act_append,fix]
      · rw [act_append]
        exact good _ inside (Or.inl ne)
    exact he e.symm
  have out : ∃ x, x ∉ S := by
    by_contra! full
    have reset : Reset δ w := by
      refine ⟨r, fun x => ?_⟩
      by_cases e : x = r
      · subst x
        exact alt.resolve_right fun h => h.1 (full _)
      exact good x (full x) (Or.inl e)
    have le := card_le_univ S
    rw [Fintype.card_fin] at le
    have := bad w reset
    omega
  refine ⟨S, w, hr, out, short, good, alt, ?_⟩
  intro x hx b ent keep
  by_contra! blocked
  have more : insert x S ∈ family := by
    refine mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem hr, b :: w, ?_, ?_⟩
    · rw [List.length_cons, card_insert_of_notMem hx]; omega
    intro y hy active
    change act δ w (δ y b) = r
    rcases mem_insert.mp hy with e | inside
    · subst y
      apply good _ ent
      by_cases er : δ x b = r
      · exact Or.inr ⟨x, hx, b, er⟩
      exact Or.inl er
    by_cases e : y = r
    · subst y
      obtain ⟨z, hz, c, hc⟩ := active.resolve_left (fun e => e rfl)
      have h : ∃ z ∉ S, ∃ c, δ z c = r :=
        ⟨z, fun zS => hz (mem_insert_of_mem zS), c, hc⟩
      rw [keep h]
      exact good _ hr (Or.inr h)
    by_cases fixed : δ y b = y
    · rw [fixed]
      exact good _ inside (Or.inl e)
    exact blocked y inside e fixed
  have le := hi _ more
  rw [card_insert_of_notMem hx] at le
  omega


/-- It suffices that at most one state besides r can move under each
letter. A swap would occur if the final root escaped. -/
theorem common_state (hs : Strong δ) (ha : Aperiodic δ)
    (idem : ∀ b x, δ (δ x b) b = δ x b) (r : Fin n)
    (star : ∀ b x y, x ≠ r → y ≠ r → δ x b ≠ x → δ y b ≠ y → x = y) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w := by
  classical
  by_contra! bad
  have lower (w) (hw : Reset δ w) : n ≤ w.length := by
    by_contra! h
    exact bad w (by omega) hw
  obtain ⟨S, w, hr, out, _, _, _, block⟩ := obstruct ha lower r
  have conflict (x) (hx : x ∉ S) (b) (ent : δ x b ∈ S)
      (keep : (∃ z ∉ S, ∃ c, δ z c = r) → δ r b = r) : False := by
    obtain ⟨y, hy, ne, move, _⟩ := block x hx b ent keep
    have e : x = y := star b x y (fun e => hx (e.symm ▸ hr)) ne
      (fun e => hx (e ▸ ent)) move
    exact hx (e.symm ▸ hy)
  by_cases h : ∃ z ∉ S, ∃ c, δ z c = r
  · obtain ⟨z, hz, c, e⟩ := h
    exact conflict z hz c (e.symm ▸ hr) (fun _ => by rw [← e, idem])
  obtain ⟨x, hx⟩ := out
  obtain ⟨y, hy, b, into⟩ :=
    OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1.crossing hs Sᶜ
      ⟨x, mem_compl.mpr hx⟩ ⟨r, by simpa using hr⟩
  exact conflict y (mem_compl.mp hy) b (by simpa using into) (fun e => (h e).elim)

variable (a : Fin k)
  (idem : ∀ x, δ (δ x a) a = δ x a)
  (reserve : ∀ S : Finset (Fin n), S.Nonempty → (∃ x, x ∉ S) →
    ∃ (x : Fin n) (b : Fin k), x ∉ S ∧ δ x b ∈ S ∧
      ∀ y ∈ S, (δ y a = y ∨ ∃ z ∉ S, ∃ c, δ z c = y) → δ y b = y)
  (bad : ∀ w, Reset δ w → n ≤ w.length)

include reserve bad idem in
/-- Count all of S, including states displaced by a which need no
synchronization because no arrow enters them from outside. -/
theorem capacity (T : Finset (Fin n)) (ne : T.Nonempty)
    (u : List (Fin k)) (r : Fin n)
    (seed : ∀ x ∈ T, (δ x a = x ∨ ∃ z ∉ T, ∃ c, δ z c = x) → act δ u x = r) :
    T.card ≤ u.length + 1 := by
  classical
  let live (S : Finset (Fin n)) (x : Fin n) :=
    δ x a = x ∨ ∃ z ∉ S, ∃ c, δ z c = x
  let family := univ.filter fun S : Finset (Fin n) =>
    ∃ v : List (Fin k), v.length + T.card ≤ S.card + u.length ∧
      ∀ x ∈ S, live S x → act δ v x = r
  have init : T ∈ family := mem_filter.mpr
    ⟨mem_univ _, u, by omega, seed⟩
  obtain ⟨S, hS, maximal⟩ := exists_max_image family card ⟨T, init⟩
  obtain ⟨v, cost, ok⟩ := (mem_filter.mp hS).2
  have nonempty := card_pos.mp (lt_of_lt_of_le (card_pos.mpr ne) (maximal T init))
  have full (x : Fin n) : x ∈ S := by
    by_contra outside
    obtain ⟨y, b, hy, into, fix⟩ := reserve S nonempty ⟨x, outside⟩
    have more : insert y S ∈ family := by
      refine mem_filter.mpr ⟨mem_univ _, b :: v, ?_, ?_⟩
      · rw [List.length_cons, card_insert_of_notMem hy]
        omega
      intro z hz active
      change act δ v (δ z b) = r
      rcases mem_insert.mp hz with e | old
      · subst z
        exact ok _ into (Or.inr ⟨y, hy, b, rfl⟩)
      have was : live S z := by
        rcases active with e | ⟨t, ht, c, e⟩
        · exact Or.inl e
        exact Or.inr ⟨t, fun h => ht (mem_insert_of_mem h), c, e⟩
      rw [fix z old was]
      exact ok z old was
    have cap := maximal _ more
    rw [card_insert_of_notMem hy] at cap
    omega
  have upper := card_le_univ S
  rw [Fintype.card_fin] at upper
  have hw := bad (a :: v) ⟨r, fun x => ok (δ x a) (full _) (Or.inl (idem x))⟩
  rw [List.length_cons] at hw
  omega

include reserve bad idem in
theorem predecessors (y : Fin n) (hy : δ y a ≠ y) :
    ∃ p q, p ≠ y ∧ q ≠ y ∧ p ≠ q ∧ (∃ b, δ p b = y) ∧ (∃ c, δ q c = y) ∧
      ((∀ z b, z ≠ y → δ z b = y → z = p ∨ z = q) → ∀ b, δ p b ≠ δ q b) := by
  have has (p : Fin n) (ne : p ≠ y) : ∃ q, q ≠ y ∧ p ≠ q ∧ ∃ b, δ q b = y := by
    by_contra! no
    have help : ∀ x ∈ ({y,p} : Finset (Fin n)),
        (δ x a = x ∨ ∃ z ∉ ({y,p} : Finset (Fin n)), ∃ c, δ z c = x) →
          act δ [] x = p := by
      intro x hx live
      rcases mem_insert.mp hx with e|hp
      · subst x
        obtain ⟨z, hz, c, hc⟩ := live.resolve_left hy
        simp at hz
        exact (no z hz.1 (Ne.symm hz.2) c hc).elim
      exact mem_singleton.mp hp
    have cap := capacity a idem reserve bad {y,p} (by simp) [] p help
    simp [Ne.symm ne] at cap
  obtain ⟨p, hp, _, bp⟩ := has (δ y a) hy
  obtain ⟨q, hq, pq, bq⟩ := has p hp
  refine ⟨p, q, hp, hq, pq, bp, bq, ?_⟩
  intro only b e
  have h := capacity a idem reserve bad {y,p,q} (by simp) [b] (δ q b) (by
    intro x hx live
    change δ x b = δ q b
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · obtain ⟨z, hz, c, hc⟩ := live.resolve_left hy
      simp at hz
      exact ((only z c hz.1 hc).elim hz.2.1 hz.2.2).elim
    · exact e
    rfl)
  simp [Ne.symm hp, Ne.symm hq, pq] at h


include bad reserve in
/-- A cut and a specific loss for each possible final state, including
the extra information that the lost state has no outside predecessor. -/
theorem loss (ha : Aperiodic δ) (r : Fin n) :
    ∃ (S : Finset (Fin n)) (w : List (Fin k)) (x y : Fin n) (b : Fin k),
      r ∈ S ∧ w.length < S.card ∧
      (∀ t ∈ S, (t ≠ r ∨ ∃ z ∉ S, ∃ c, δ z c = r) → act δ w t = r) ∧
      (act δ w r = r ∨ (act δ w r ∉ S ∧
        ∀ u, act δ u r = r → act δ u (act δ w r) ∈ S → act δ u (act δ w r) = r)) ∧
      x ∉ S ∧ δ x b ∈ S ∧ y ∈ S ∧ y ≠ r ∧ δ y a ≠ y ∧
      (∀ z c, δ z c = y → z ∈ S) ∧ δ y b ≠ y ∧ act δ w (δ y b) ≠ r ∧
      (∀ z ∉ S, ∀ c, δ z c ∈ S →
        ((∃ t ∉ S, ∃ d, δ t d = r) → δ r c = r) →
        ∃ t ∈ S, t ≠ r ∧ δ t c ≠ t ∧ act δ w (δ t c) ≠ r) := by
  obtain ⟨S,w,hr,out,hw,ok,alt,block⟩ := obstruct ha bad r
  obtain ⟨x,b,hx,ent,fix⟩ := reserve S ⟨r,hr⟩ out
  obtain ⟨y,hy,ne,moved,escape⟩ := block x hx b ent (fun h => fix r hr (Or.inr h))
  refine ⟨S,w,x,y,b,hr,hw,ok,alt,hx,ent,hy,ne,?_,?_,moved,escape,block⟩
  · exact fun e => moved (fix y hy (Or.inl e))
  intro z c he
  by_contra outside
  exact moved (fix y hy (Or.inr ⟨z,outside,c,he⟩))

include bad reserve in
/-- If a moves at most two states then both must have an interfering
transition paired with a move by a state fixed by a. The two transitions
cannot be emulated on the cut by an isolated move. -/
theorem two (ha : Aperiodic δ)
    (small : ∀ p q z, δ p a ≠ p → δ q a ≠ q → δ z a ≠ z →
      p = q ∨ p = z ∨ q = z)
    (r : Fin n) (hr : δ r a ≠ r) :
    ∃ (x y : Fin n) (b : Fin k), y ≠ r ∧ δ y a ≠ y ∧ δ x a = x ∧
      δ x b ≠ x ∧ δ y b ≠ y ∧ (∀ c, δ x c ≠ y) ∧
      (∀ c, δ x c = δ x b → ∃ t, t ≠ x ∧ δ t c ≠ t) := by
  obtain ⟨S,w,x,y,b,hR,_,_,_,hx,ent,hy,ne,mov,pred,mb,_,block⟩ := loss a reserve bad ha r
  have fixed : δ x a = x := by
    by_contra m
    rcases small y r x mov hr m with eq|eq|eq
    · exact ne eq
    · exact hx (eq ▸ hy)
    exact hx (eq ▸ hR)
  refine ⟨x,y,b,ne,mov,fixed,fun e => hx (e ▸ ent),mb,fun c e => hx (pred x c e),?_⟩
  intro c hc
  by_cases h : δ r c = r
  · obtain ⟨t,ht,_,move,_⟩ := block x hx c (hc.symm ▸ ent) (fun _ => h)
    exact ⟨t,fun e => hx (e ▸ ht),move⟩
  exact ⟨r,fun e => hx (e ▸ hR),h⟩

theorem main : H1 → H2 → OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ n k δ hn hs ha rank count needed cut idem many res _ exactn
  obtain ⟨a, reserve⟩ := res
  by_contra! nope
  have bad (w) (hw : Reset δ w) : n ≤ w.length := by
    by_contra! short
    exact nope w (by omega) hw
  have cap := capacity a (idem a) reserve bad
  have pred := predecessors a (idem a) reserve bad
  have obstruction := loss a reserve bad ha
  suffices ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w by
    obtain ⟨w,le,hw⟩ := this
    exact nope w le hw
  by_cases small : ∀ p q z, δ p a ≠ p → δ q a ≠ q → δ z a ≠ z →
      p = q ∨ p = z ∨ q = z
  · refine h₁ n k δ hn hs ha rank count needed cut idem many a reserve exactn
      cap pred obstruction ?_ (two a reserve bad ha small)
    obtain ⟨_,_,_,p,_,_,_,_,_,_,_,_,_,hp,_⟩ := obstruction ⟨0,hn⟩
    obtain ⟨_,_,_,q,_,_,_,_,_,_,_,_,ne,hq,_⟩ := obstruction p
    refine ⟨p,q,hp,hq,Ne.symm ne,?_⟩
    intro z hz
    exact (small z p q hz hp hq).imp_right fun e => e.resolve_right (Ne.symm ne)
  push Not at small
  exact h₂ n k δ hn hs ha rank count needed cut idem many a reserve exactn
    cap pred obstruction small

end OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1_H1_R1_H1_R1
