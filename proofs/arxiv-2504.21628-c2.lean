import OMAStatements.S_arxiv_2504_21628_c2

-- Credit: @pankajarm
-- The mathematics is due to Tianyue Li and Zan-Bo Zhang, A Bang-Jensen-Gutin-Li
-- type condition for pancyclicity in digraphs, arXiv:2610.35063, Theorem 1.5.
-- We use the strong version in its abstract. The conjecture and the near-Hamilton
-- cycle argument are due to Zan-Bo Zhang, Wenhao Wu and Weihua He,
-- arXiv:2504.21628, Conjecture 1 and Theorem 1.5. The Hamilton cycle argument
-- uses the method of Bang-Jensen, Gutin and Li, Sufficient conditions for a
-- digraph to be Hamiltonian (1996), and the multi-insertion technique.
-- For the cycle insertion count see Häggkvist and Thomassen, On pancyclic
-- digraphs (1976), and for the path count Bondy and Thomassen (1977).
-- Google DeepMind's Formal Papers authors have formalized insertion lemmas
-- in PaperLib/Combinatorics/Digraph/CycleInsertion.lean. The Lean here is
-- independent, using only Mathlib and the edition statement.
-- @dogaozden posted the parent statement and sink disproof in PRs #97052
-- and #97361 on 2026-11-29. @stepsii raised the omission of strong connectivity
-- in #159363 on 2026-11-30, confirmed by @hermitokatt on 2026-12-01.
-- @drdedge identified the Li and Zhang proof in #159363 on 2026-12-26.
-- Only this Lean proof is claimed.

namespace OMA.S_arxiv_2504_21628_c2

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

section
omit [Fintype V] [DecidableEq V]
variable {D : Digraph V}

def Slot (b : List V) (x y : V) : Prop :=
  ∃ l r, b = l ++ x :: y :: r

def Fits (D : Digraph V) (b p : List V) : Prop :=
  ∃ x y a z, Slot b x y ∧ p.head? = some a ∧ p.getLast? = some z ∧
    D.Adj x a ∧ D.Adj z y

inductive Packed (D : Digraph V) (b : List V) : List V → Prop
  | nil : Packed D b []
  | join {p q : List V} : Fits D b p → Packed D b q → Packed D b (p ++ q)

lemma slot_cons {b : List V} {u a c : V} :
    Slot (u :: b) a c ↔ (u = a ∧ b.head? = some c) ∨ Slot b a c := by
  constructor
  · rintro ⟨l, r, h⟩
    cases l with
    | nil => simp at h; exact Or.inl ⟨h.1, by rw [h.2]; rfl⟩
    | cons x l =>
      simp at h
      exact Or.inr ⟨l, r, h.2⟩
  · rintro (⟨rfl, h⟩ | ⟨l, r, h⟩)
    · cases b with
      | nil => simp at h
      | cons x b =>
        simp at h
        subst x
        exact ⟨[], b, rfl⟩
    · exact ⟨u :: l, r, by rw [h]; rfl⟩

lemma slot_cases {l r : List V} {x y a c : V}
    (h : Slot (l ++ x :: y :: r) a c) (hne : a ≠ x ∨ c ≠ y) (p : List V) :
    Slot (l ++ x :: (p ++ y :: r)) a c := by
  induction l with
  | nil =>
    simp only [List.nil_append, slot_cons] at h ⊢
    rcases h with ⟨rfl, hc⟩ | h
    · simp at hc
      exact (hne.elim (fun e => e rfl) (fun e => e hc.symm)).elim
    · right
      have h' : Slot (y :: r) a c := slot_cons.mpr h
      obtain ⟨l, t, e⟩ := h'
      exact ⟨p ++ l, t, by rw [e, List.append_assoc]⟩
  | cons u l ih =>
    rw [List.cons_append, slot_cons] at h ⊢
    rcases h with ⟨hu, hc⟩ | h
    · left
      refine ⟨hu, ?_⟩
      cases l <;> simpa using hc
    · exact Or.inr (ih h)

lemma keep_slot {b p : List V} {x y : V} (h : Slot b x y) :
    ∃ q : List V, q.Perm (b ++ p) ∧ q.head? = b.head? ∧ q.getLast? = b.getLast? ∧
      (∀ a c, Slot b a c → a ≠ x ∨ c ≠ y → Slot q a c) ∧
      (b.IsChain D.Adj → p.IsChain D.Adj →
        (∀ a ∈ p.head?, D.Adj x a) → (∀ c ∈ p.getLast?, D.Adj c y) → q.IsChain D.Adj) := by
  obtain ⟨l, r, rfl⟩ := h
  refine ⟨l ++ x :: (p ++ y :: r), ?_, ?_, ?_, fun _ _ h₁ h₂ => slot_cases h₁ h₂ p, ?_⟩
  · rw [List.append_assoc, List.cons_append]
    simpa only [List.append_assoc, List.singleton_append] using
      (List.perm_append_comm (l₁ := p) (l₂ := y :: r)).append_left (l ++ [x])
  · cases l <;> rfl
  · rw [List.getLast?_append_cons, List.getLast?_append_cons,
      List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_cons, List.getLast?_cons_cons]
  · intro hb hp hx hy
    obtain ⟨hl, ht, he⟩ := List.isChain_append.mp hb
    apply hl.append
    · cases p with
      | nil => exact ht
      | cons v p =>
        apply List.IsChain.cons
        · exact hp.append (List.isChain_cons.mp ht).2 (by simpa using hy)
        · simpa using hx
    · simpa using he

lemma transfer {b c p : List V} {x y : V}
    (h : Packed D b p) (hs : ∀ a z, Slot b a z → a ≠ x ∨ z ≠ y → Slot c a z)
    (hf : ∀ l r, p = l ++ r → Packed D b r → ∀ a ∈ l.getLast?, ¬ D.Adj a y) :
    Packed D c p := by
  induction h with
  | nil => exact .nil
  | @join l r h₁ h₂ ih =>
    obtain ⟨a, z, u, v, hslot, hu, hv, hau, hvz⟩ := h₁
    have hz : z ≠ y := by
      rintro rfl
      exact hf l r rfl h₂ v (by simp [hv]) hvz
    refine .join ⟨a, z, u, v, hs a z hslot (.inr hz), hu, hv, hau, hvz⟩ (ih ?_)
    intro m t he ht w hw
    apply hf (l ++ m) t (by rw [List.append_assoc, he]) ht w
    exact List.mem_getLast?_append_of_mem_getLast? hw

lemma longest_block {b p : List V} {y : V}
    (h : ∃ l r, p = l ++ r ∧ Packed D b r ∧ ∃ a ∈ l.getLast?, D.Adj a y) :
    ∃ l r, p = l ++ r ∧ Packed D b r ∧ (∃ a ∈ l.getLast?, D.Adj a y) ∧
      ∀ m t, r = m ++ t → Packed D b t → ∀ a ∈ m.getLast?, ¬ D.Adj a y := by
  obtain ⟨l, r, rfl, hr, a, ha, hy⟩ := h
  induction r using (measure (@List.length V)).wf.induction generalizing l a with
  | h r ih =>
    by_cases hmore : ∃ m t, r = m ++ t ∧ Packed D b t ∧ ∃ z ∈ m.getLast?, D.Adj z y
    · obtain ⟨m, t, rfl, ht, z, hz, hzy⟩ := hmore
      have hm : m ≠ [] := by rintro rfl; simp at hz
      have hlen : t.length < (m ++ t).length := by simp [List.length_pos_iff.mpr hm]
      have hlast : z ∈ (l ++ m).getLast? := List.mem_getLast?_append_of_mem_getLast? hz
      simpa only [List.append_assoc] using ih t hlen (l ++ m) ht z hlast hzy
    · exact ⟨l, r, rfl, hr, ⟨a, ha, hy⟩, fun m t he ht z hz hzy =>
        hmore ⟨m, t, he, ht, z, hz, hzy⟩⟩

lemma first_fit {b p : List V} (h : Packed D b p) (hne : p ≠ []) :
    ∃ x y, Slot b x y ∧ (∀ a ∈ p.head?, D.Adj x a) ∧
      ∃ l r, p = l ++ r ∧ Packed D b r ∧ ∃ a ∈ l.getLast?, D.Adj a y := by
  cases h with
  | nil => exact (hne rfl).elim
  | @join l r h₁ h₂ =>
    obtain ⟨x, y, a, z, hs, ha, hz, hxa, hzy⟩ := h₁
    have hl : l ≠ [] := by rintro rfl; simp at ha
    exact ⟨x, y, hs, by simpa [List.head?_append_of_ne_nil _ hl, ha] using hxa,
      l, r, rfl, h₂, z, by simp [hz], hzy⟩

lemma weave {b p : List V} (hb : b.IsChain D.Adj) (hp : p.IsChain D.Adj)
    (h : Packed D b p) :
    ∃ q : List V, q.Perm (b ++ p) ∧ q.IsChain D.Adj ∧
      q.head? = b.head? ∧ q.getLast? = b.getLast? := by
  induction p using (measure (@List.length V)).wf.induction generalizing b with
  | h p ih =>
    by_cases hne : p = []
    · subst p
      exact ⟨b, by simp, hb, rfl, rfl⟩
    obtain ⟨x, y, hs, hx, hf⟩ := first_fit h hne
    obtain ⟨l, r, rfl, hr, ⟨z, hz, hzy⟩, hf'⟩ := longest_block hf
    have hl : l ≠ [] := by rintro rfl; simp at hz
    obtain ⟨c, hc, hhead, hlast, hslots, hchain⟩ := keep_slot (p := l) (D := D) hs
    have hcx : ∀ a ∈ l.head?, D.Adj x a := by
      simpa [List.head?_append_of_ne_nil _ hl] using hx
    have hcy : ∀ a ∈ l.getLast?, D.Adj a y := by
      rw [show l.getLast? = some z from hz]
      simpa using hzy
    have hlen : r.length < (l ++ r).length := by simp [List.length_pos_iff.mpr hl]
    obtain ⟨q, hq, hqch, hqh, hql⟩ := ih r hlen (hchain hb hp.left_of_append hcx hcy)
      hp.right_of_append (transfer hr hslots hf')
    exact ⟨q, by rw [← List.append_assoc]; exact hq.trans (hc.append_right r),
      hqch, hqh.trans hhead, hql.trans hlast⟩

lemma propagate {b : List V} {z : V}
    (hb : b.IsChain D.Adj) (hz : z ∉ b)
    (ha : ∀ u ∈ b, ∀ v ∈ b, D.Adj u z → D.Adj u v → v ≠ z → D.Adj v z ∨ D.Adj z v)
    (hn : ∀ u v, Slot b u v → D.Adj u z → ¬ D.Adj z v)
    (hh : ∀ x ∈ b.head?, D.Adj x z) : ∀ t ∈ b.getLast?, D.Adj t z := by
  induction b with
  | nil => simp
  | cons x b ih =>
    cases b with
    | nil => simpa using hh
    | cons y b =>
      have hx : D.Adj x z := hh x (by simp)
      have hxy := (List.isChain_cons_cons.mp hb).1
      have hyz : D.Adj y z := by
        have hy : y ≠ z := by rintro rfl; simp at hz
        exact (ha x (by simp) y (by simp) hx hxy hy).resolve_right (hn x y ⟨[], b, rfl⟩ hx)
      have htail := ih (List.isChain_cons_cons.mp hb).2 (fun h => hz (List.mem_cons_of_mem _ h))
        (fun u hu v hv => ha u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
        (fun u v huv => hn u v (slot_cons.mpr (.inr huv))) (by simpa using hyz)
      simpa using htail

lemma advance {b : List V} {x y z : V}
    (hb : b.IsChain D.Adj) (h : Slot b x y) (hy : D.Adj x z)
    (ha : ∀ u ∈ b, ∀ v ∈ b, D.Adj u z → D.Adj u v → v ≠ z → D.Adj v z ∨ D.Adj z v)
    (hn : ∀ u v, Slot b u v → D.Adj u z → ¬ D.Adj z v)
    (hz : z ∉ b) : ∀ t ∈ b.getLast?, D.Adj t z := by
  obtain ⟨l, r, rfl⟩ := h
  have htail : ∀ t ∈ (x :: y :: r).getLast?, D.Adj t z :=
    propagate hb.right_of_append (fun h => hz (List.mem_append_right _ h))
      (fun u hu v hv => ha u (List.mem_append_right _ hu) v (List.mem_append_right _ hv))
      (fun u v huv => hn u v (by
        obtain ⟨m, n, e⟩ := huv
        exact ⟨l ++ m, n, by rw [List.append_assoc, e]⟩)) (by simpa using hy)
  simpa [List.getLast?_append_cons] using htail

lemma packed_append {b p q : List V} (hp : Packed D b p) (hq : Packed D b q) :
    Packed D b (p ++ q) := by
  induction hp with
  | nil => exact hq
  | join h₁ _ ih => rw [List.append_assoc]; exact .join h₁ ih

lemma packed_extend {b p : List V} {z : V} (hp : Packed D b p)
    (h : ∀ a ∈ p.getLast?, D.Adj a z)
    (hb : b.IsChain D.Adj) (hz : z ∉ b)
    (ha : ∀ u ∈ b ++ p, ∀ v ∈ b, D.Adj u z → D.Adj u v → v ≠ z → D.Adj v z ∨ D.Adj z v)
    (hn : ¬ Packed D b (p ++ [z])) (hne : p ≠ []) :
    ∀ t ∈ b.getLast?, D.Adj t z := by
  have hno : ∀ u v, Slot b u v → D.Adj u z → ¬ D.Adj z v := by
    intro u v huv hu hv
    exact hn (packed_append hp (.join (p := [z]) ⟨u, v, z, z, huv, rfl, rfl, hu, hv⟩ .nil))
  induction hp with
  | nil => exact (hne rfl).elim
  | @join l r h₁ h₂ ih =>
    by_cases hr : r = []
    · subst r
      rw [List.append_nil] at h hn ha
      obtain ⟨x, y, a, v, hs, ha', hv, hxa, hvy⟩ := h₁
      have hvz := h v (by simp [hv])
      have hvm : v ∈ l := List.mem_of_mem_getLast? (by rw [hv]; simp)
      have hym : y ∈ b := by
        obtain ⟨m, n, e⟩ := hs
        simp [e]
      have hyz := (ha v (List.mem_append_right _ hvm) y hym hvz hvy (by
        rintro rfl
        obtain ⟨m, n, e⟩ := hs
        simp [e] at hz)).resolve_right (fun hzy => hn (by
          have hl : l ≠ [] := by rintro rfl; simp at ha'
          rw [← List.append_nil (l ++ [z])]
          exact .join (p := l ++ [z]) ⟨x, y, a, z, hs,
            by rw [List.head?_append_of_ne_nil _ hl, ha'], by simp, hxa, hzy⟩ .nil))
      obtain ⟨m, n, e⟩ := hs
      rw [e] at hb hz hno ha ⊢
      have htail : ∀ t ∈ (y :: n).getLast?, D.Adj t z :=
        propagate (List.isChain_cons.mp hb.right_of_append).2
          (fun he => hz (List.mem_append_right _ (List.mem_cons_of_mem _ he)))
          (fun u hu w hw => ha u (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hu)))
            w (List.mem_append_right _ (List.mem_cons_of_mem _ hw)))
          (fun u w huw => hno u w (by
            obtain ⟨s, t, e'⟩ := huw
            exact ⟨m ++ x :: s, t, by rw [List.append_assoc, List.cons_append, e']⟩))
          (by simpa using hyz)
      simpa [List.getLast?_append_cons] using htail
    · exact ih (fun a he => h a (List.mem_getLast?_append_of_mem_getLast? he))
        (fun u hu v hv => ha u (by
          rw [List.mem_append] at hu ⊢
          exact hu.imp id (List.mem_append_right _)) v hv)
        (fun he => hn (by rw [List.append_assoc]; exact .join h₁ he)) hr

end

def Circuit (D : Digraph V) (c : List V) : Prop :=
  c.Nodup ∧ c.IsChain D.Adj ∧ ∃ x y, c.head? = some x ∧ c.getLast? = some y ∧ D.Adj y x

def On (D : Digraph V) (S : Finset V) (x y : V) : Prop :=
  ∃ p : List V, p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧ p.IsChain D.Adj ∧
    p.toFinset ⊆ S

def PairOn (D : Digraph V) (S : Finset V) (x : V) : Prop :=
  ∃ y ∈ S, x ≠ y ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x ∧
    ∃ z ∈ S, (D.Adj z x ∧ D.Adj z y) ∨ (D.Adj x z ∧ D.Adj y z)

def degOn (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) (x : V) : ℕ :=
  (S.filter (D.Adj x)).card + (S.filter (fun y => D.Adj y x)).card

structure Good (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) : Prop where
  loopless : ∀ x, ¬ D.Adj x x
  strong : ∀ x ∈ S, ∀ y ∈ S, On D S x y
  heavy : ∀ x ∈ S, PairOn D S x → S.card ≤ degOn D S x

section
omit [Fintype V]
variable {D : Digraph V} [DecidableRel D.Adj]

lemma light_adj {S : Finset V} {x y z : V} (h : Good D S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y)
    (hl : degOn D S x < S.card)
    (hc : (D.Adj z x ∧ D.Adj z y) ∨ (D.Adj x z ∧ D.Adj y z)) :
    D.Adj x y ∨ D.Adj y x := by
  by_contra hn
  rw [not_or] at hn
  exact hl.not_ge (h.heavy x hx ⟨y, hy, hxy, hn.1, hn.2, z, hz, hc⟩)

lemma split_degree {S T : Finset V} (h : Disjoint S T) (x : V) :
    degOn D (S ∪ T) x = degOn D S x + degOn D T x := by
  have hd (P : V → Prop) [DecidablePred P] :
      Disjoint (S.filter P) (T.filter P) :=
    h.mono (filter_subset _ _) (filter_subset _ _)
  rw [degOn, filter_union, filter_union, card_union_of_disjoint (hd _),
    card_union_of_disjoint (hd _), degOn, degOn]
  omega

lemma deg_step {x z : V} {b : List V} (h : x ∉ b) :
    degOn D (x :: b).toFinset z =
      degOn D b.toFinset z + (if D.Adj z x then 1 else 0) + (if D.Adj x z then 1 else 0) := by
  have hc (P : V → Prop) [DecidablePred P] :
      ((insert x b.toFinset).filter P).card = (b.toFinset.filter P).card +
        (if P x then 1 else 0) := by
    rw [filter_insert]
    split
    · rw [card_insert_of_notMem (fun hm => h (List.mem_toFinset.mp (mem_filter.mp hm).1))]
    · simp
  rw [List.toFinset_cons, degOn, hc, hc, degOn]
  omega

lemma slot_count {b : List V} {x s t : V} (hb : b.Nodup)
    (hs : b.head? = some s) (ht : b.getLast? = some t)
    (h : ∀ u v, Slot b u v → D.Adj u x → ¬ D.Adj x v) :
    degOn D b.toFinset x ≤ b.length - 1 + (if D.Adj x s then 1 else 0) +
      (if D.Adj t x then 1 else 0) := by
  induction b generalizing s with
  | nil => simp at hs
  | cons a b ih =>
    obtain ⟨ha, hb⟩ := List.nodup_cons.mp hb
    simp at hs
    subst s
    rw [deg_step ha]
    cases b with
    | nil =>
      simp at ht
      subst t
      simp [degOn]
    | cons c b =>
      have ht' : (c :: b).getLast? = some t := by simpa using ht
      have hh := ih hb (s := c) rfl ht' (fun u v huv => h u v (slot_cons.mpr (.inr huv)))
      have hn := h a c ⟨[], b, rfl⟩
      simp only [List.length_cons] at hh ⊢
      by_cases hax : D.Adj a x
      · simp only [if_pos hax, if_neg (hn hax)] at hh ⊢
        omega
      · rw [if_neg hax]
        split at hh <;> omega

lemma slot_bound {b : List V} {x : V} (hb : b.Nodup)
    (h : ∀ u v, Slot b u v → D.Adj u x → ¬ D.Adj x v) :
    degOn D b.toFinset x ≤ b.length + 1 := by
  cases b with
  | nil => simp [degOn]
  | cons s b =>
    have hc := slot_count hb (s := s) rfl (List.getLast?_eq_getLast_of_ne_nil (by simp)) h
    simp only [List.length_cons] at hc ⊢
    split at hc <;> split at hc <;> omega

lemma slot_bound_end {b : List V} {x : V} (hb : b.Nodup)
    (h : ∀ u v, Slot b u v → D.Adj u x → ¬ D.Adj x v)
    (he : (∀ y ∈ b.getLast?, ¬ D.Adj y x) ∨ (∀ y ∈ b.head?, ¬ D.Adj x y)) :
    degOn D b.toFinset x ≤ b.length := by
  cases b with
  | nil => simp [degOn]
  | cons s b =>
    have ht := List.getLast?_eq_getLast_of_ne_nil (l := s :: b) (by simp)
    have hc := slot_count hb (s := s) rfl ht h
    simp only [List.length_cons] at hc ⊢
    rcases he with he | he
    · rw [if_neg (he _ (by rw [ht]; simp))] at hc
      split at hc <;> omega
    · rw [if_neg (he s (by simp))] at hc
      split at hc <;> omega

omit [DecidableEq V] in
lemma slot_mem {b : List V} {u v : V} (h : Slot b u v) : u ∈ b ∧ v ∈ b := by
  obtain ⟨l, r, rfl⟩ := h
  simp

lemma pack_one {b : List V} {z : V} (hb : b.Nodup)
    (h : b.length + 2 ≤ degOn D b.toFinset z) : Packed D b [z] := by
  by_contra hn
  have hs : ∀ u v, Slot b u v → D.Adj u z → ¬ D.Adj z v := by
    intro u v huv hu hv
    exact hn (.join (p := [z]) ⟨u, v, z, z, huv, rfl, rfl, hu, hv⟩ .nil)
  have := slot_bound hb hs
  omega

lemma pack_step {S : Finset V} {b l : List V} {z : V}
    (hD : Good D S) (hb : b.Nodup) (hchain : b.IsChain D.Adj)
    (hbs : b.toFinset ⊆ S) (hls : l.toFinset ⊆ S) (hz : z ∈ S) (hzout : z ∉ b)
    (hdegree : S.card ≤ degOn D S z → b.length + 2 ≤ degOn D b.toFinset z)
    (hstart : ∀ x ∈ b.getLast?, D.Adj x z → S.card ≤ degOn D S z)
    (hp : Packed D b l) (hne : l ≠ []) (hl : ∀ x ∈ l.getLast?, D.Adj x z) :
    Packed D b (l ++ [z]) := by
  by_contra hn
  have hlight : degOn D S z < S.card := by
    by_contra hh
    exact hn (packed_append hp (pack_one hb (hdegree (le_of_not_gt hh))))
  have ha : ∀ u ∈ b ++ l, ∀ v ∈ b, D.Adj u z → D.Adj u v → v ≠ z → D.Adj v z ∨ D.Adj z v := by
    intro u hu v hv huz huv hne'
    have hus : u ∈ S := (List.mem_append.mp hu).elim
      (fun he => hbs (List.mem_toFinset.mpr he)) (fun he => hls (List.mem_toFinset.mpr he))
    exact (light_adj hD hz (hbs (List.mem_toFinset.mpr hv))
      hus hne'.symm hlight (.inl ⟨huz, huv⟩)).symm
  have hlast := packed_extend hp hl hchain hzout ha hn hne
  have hbne : b ≠ [] := by
    obtain ⟨x, y, hs, _⟩ := first_fit hp hne
    exact List.ne_nil_of_mem (slot_mem hs).1
  have ht := List.getLast?_eq_getLast_of_ne_nil hbne
  have hlm : b.getLast hbne ∈ b.getLast? := by rw [ht]; simp
  exact hlight.not_ge (hstart _ hlm (hlast _ hlm))

omit [DecidableRel D.Adj] in
lemma pack_more {b l g : List V} (hp : Packed D b l)
    (hn : l ≠ []) (hc : (l ++ g).IsChain D.Adj)
    (he : ∀ (p : List V) (z : V), p ≠ [] → Packed D b p →
      p.toFinset ⊆ (l ++ g).toFinset → z ∈ g →
      (∀ x ∈ p.getLast?, D.Adj x z) → Packed D b (p ++ [z])) :
    Packed D b (l ++ g) := by
  induction g generalizing l with
  | nil => simpa using hp
  | cons z g ih =>
    have hx : ∀ x ∈ l.getLast?, D.Adj x z :=
      fun x hx => (List.isChain_append.mp hc).2.2 x hx z (by simp)
    have hq := he l z hn hp (by rw [List.toFinset_append]; exact subset_union_left)
      (by simp) hx
    rw [show l ++ z :: g = (l ++ [z]) ++ g by simp] at hc ⊢
    exact ih hq (by simp) hc (fun p v hne hh hsub hv =>
      he p v hne hh (by simpa using hsub) (List.mem_cons_of_mem _ hv))

lemma pack_gap {S : Finset V} {b g : List V}
    (hD : Good D S) (hb : b.Nodup) (hchain : b.IsChain D.Adj)
    (hbs : b.toFinset ⊆ S) (hg : g.IsChain D.Adj) (hgs : g.toFinset ⊆ S)
    (hdis : Disjoint b.toFinset g.toFinset)
    (hdegree : ∀ z ∈ g, S.card ≤ degOn D S z → b.length + 2 ≤ degOn D b.toFinset z)
    (hstart : ∀ z ∈ g, ∀ x ∈ b.getLast?, D.Adj x z → S.card ≤ degOn D S z)
    (hfirst : ∀ z ∈ g.head?, S.card ≤ degOn D S z) :
    Packed D b g := by
  cases g with
  | nil => exact .nil
  | cons x g =>
    have hp := pack_one hb (hdegree x (by simp) (hfirst x (by simp)))
    refine pack_more (g := g) hp (by simp) hg ?_
    intro p z hn hpack hsub hz hlast
    have hm : z ∈ x :: g := List.mem_cons_of_mem _ hz
    have hu : z ∈ (x :: g).toFinset := List.mem_toFinset.mpr hm
    exact pack_step hD hb hchain hbs (hsub.trans hgs) (hgs hu)
      (fun he => disjoint_left.mp hdis (List.mem_toFinset.mpr he) hu)
      (hdegree z hm) (hstart z hm) hpack hn hlast

section
omit [DecidableRel D.Adj]

def Link (D : Digraph V) (R : Finset V) (a b : V) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, D.Adj a x ∧ On D R x y ∧ D.Adj y b

def Back (D : Digraph V) : Digraph V := ⟨fun x y => D.Adj y x⟩

lemma back_on {R : Finset V} {x y : V} (h : On D R x y) : On (Back D) R y x := by
  obtain ⟨p, hh, ht, hn, hc, hs⟩ := h
  refine ⟨p.reverse, by simpa using ht, by simpa using hh, List.nodup_reverse.mpr hn,
    List.isChain_reverse.mpr hc, ?_⟩
  simpa using hs

lemma on_unit {R : Finset V} {x : V} (hx : x ∈ R) : On D R x x :=
  ⟨[x], rfl, rfl, by simp, List.isChain_singleton _, by simpa using hx⟩

lemma on_suffix {R : Finset V} {x y : V} {l r : List V}
    (h : (l ++ x :: r).IsChain D.Adj) (hn : (l ++ x :: r).Nodup)
    (he : (l ++ x :: r).getLast? = some y)
    (hs : (l ++ x :: r).toFinset ⊆ R) : On D R x y := by
  rw [List.getLast?_append_cons] at he
  exact ⟨x :: r, rfl, he, hn.of_append_right, h.right_of_append,
    fun v hv => hs (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hv)))⟩

lemma on_prepend {R : Finset V} {x y z : V}
    (hx : x ∈ R) (hxy : D.Adj x y) (h : On D R y z) : On D R x z := by
  obtain ⟨p, hh, ht, hn, hc, hs⟩ := h
  by_cases hm : x ∈ p
  · obtain ⟨l, r, rfl⟩ := List.append_of_mem hm
    exact on_suffix hc hn ht hs
  · refine ⟨x :: p, rfl, ?_, List.nodup_cons.mpr ⟨hm, hn⟩,
      hc.cons (by simpa [hh] using hxy), ?_⟩
    · rw [List.getLast?_cons_of_ne_nil (by rintro rfl; simp at hh)]
      exact ht
    · rw [List.toFinset_cons]
      exact insert_subset hx hs

lemma on_append {R : Finset V} {x y z : V}
    (hz : z ∈ R) (hyz : D.Adj y z) (h : On D R x y) : On D R x z :=
  back_on (on_prepend (D := Back D) hz hyz (back_on h))

lemma link_from {R : Finset V} {a b x : V} (hx : x ∈ R) (ha : D.Adj a x)
    (hb : D.Adj x b) : Link D R a b :=
  ⟨x, hx, x, hx, ha, on_unit hx, hb⟩

lemma link_in {R : Finset V} {a b x y : V} (hx : x ∈ R) (hy : y ∈ R)
    (ha : D.Adj a x) (hxy : D.Adj x y) (hb : D.Adj y b) : Link D R a b :=
  ⟨x, hx, y, hy, ha, on_prepend hx hxy (on_unit hy), hb⟩

lemma path_cut {S C : Finset V} {a b : V} (h : On D S a b)
    (ha : a ∈ C) (hb : b ∉ C) :
    ∃ x ∈ C, ∃ y ∈ S \ C, D.Adj x y ∧ On D (S \ C) y b := by
  obtain ⟨p, hh, ht, hn, hc, hs⟩ := h
  induction p using (measure (@List.length V)).wf.induction generalizing a with
  | h p ih =>
    cases p with
    | nil => simp at hh
    | cons x p =>
      simp at hh
      subst x
      cases p with
      | nil =>
        simp at ht
        exact (hb (ht ▸ ha)).elim
      | cons y p =>
        have htail := (List.isChain_cons_cons.mp hc).2
        have hnd := (List.nodup_cons.mp hn).2
        have hsub : (y :: p).toFinset ⊆ S := fun z hz =>
          hs (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hz)))
        have hlast : (y :: p).getLast? = some b := by simpa using ht
        by_cases hy : y ∈ C
        · exact ih (y :: p) (by change (y :: p).length < (a :: y :: p).length; simp) (a := y) hy rfl hlast hnd htail hsub
        by_cases hnC : ∃ z ∈ p, z ∈ C
        · obtain ⟨z, hz, hzC⟩ := hnC
          obtain ⟨l, r, rfl⟩ := List.append_of_mem hz
          rw [← List.cons_append] at htail hnd hsub hlast
          have hlast' : (z :: r).getLast? = some b := by
            rw [List.getLast?_append_cons] at hlast
            exact hlast
          have hsub' : (z :: r).toFinset ⊆ S := fun v hv =>
            hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hv)))
          exact ih (z :: r) (by change (z :: r).length < (a :: y :: (l ++ z :: r)).length; simp; omega) (a := z) hzC rfl hlast' hnd.of_append_right htail.right_of_append hsub'
        · refine ⟨a, ha, y, mem_sdiff.mpr ⟨hsub (by simp), hy⟩,
            (List.isChain_cons_cons.mp hc).1, y :: p, rfl, hlast, hnd, htail, ?_⟩
          intro z hz
          refine mem_sdiff.mpr ⟨hsub hz, ?_⟩
          rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | hm
          · exact hy
          · exact fun h => hnC ⟨z, hm, h⟩

lemma path_cut_back {S C : Finset V} {a b : V} (h : On D S a b)
    (ha : a ∉ C) (hb : b ∈ C) :
    ∃ x ∈ S \ C, ∃ y ∈ C, On D (S \ C) a x ∧ D.Adj x y := by
  obtain ⟨y, hy, x, hx, hyx, hxa⟩ := path_cut (back_on h) hb ha
  exact ⟨x, hx, y, hy, back_on hxa, hyx⟩

end

lemma degree_sum_bound {R : Finset V} {x y : V}
    (h : ∀ w ∈ R, (¬ D.Adj x w ∨ ¬ D.Adj w y) ∧ (¬ D.Adj y w ∨ ¬ D.Adj w x)) :
    degOn D R x + degOn D R y ≤ 2 * R.card := by
  have hf (a b : V) (h' : ∀ w ∈ R, ¬ D.Adj a w ∨ ¬ D.Adj w b) :
      (R.filter (D.Adj a)).card + (R.filter (fun w => D.Adj w b)).card ≤ R.card := by
    have hd : Disjoint (R.filter (D.Adj a)) (R.filter (fun w => D.Adj w b)) := by
      rw [disjoint_left]
      intro w h1 h2
      exact (h' w (mem_filter.mp h1).1).elim
        (fun hn => hn (mem_filter.mp h1).2) (fun hn => hn (mem_filter.mp h2).2)
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h1 := hf x y (fun w hw => (h w hw).1)
  have h2 := hf y x (fun w hw => (h w hw).2)
  unfold degOn
  omega

lemma degree_omit {R : Finset V} {x y : V}
    (hy : y ∈ R) (h1 : ¬ D.Adj x y) (h2 : ¬ D.Adj y x) :
    degOn D R x = degOn D (R.erase y) x := by
  have he : R = insert y (R.erase y) := (insert_erase hy).symm
  conv_lhs => rw [he]
  simp only [degOn, filter_insert, if_neg h1, if_neg h2]

lemma degree_except {R : Finset V} {x y : V}
    (hx : x ∈ R) (h1 : ¬ D.Adj x y) (h2 : ¬ D.Adj y x) (h0 : ¬ D.Adj x x)
    (h : ∀ w ∈ R, (¬ D.Adj x w ∨ ¬ D.Adj w y) ∧ (¬ D.Adj y w ∨ ¬ D.Adj w x)) :
    degOn D R x + degOn D R y ≤ 2 * (R.card - 1) := by
  rw [degree_omit hx h0 h0, degree_omit hx h2 h1, ← card_erase_of_mem hx]
  exact degree_sum_bound (fun w hw => h w (mem_erase.mp hw).2)

lemma degree_cap {R : Finset V} {x : V}
    (hx : x ∈ R) (h0 : ¬ D.Adj x x) :
    degOn D R x ≤ 2 * (R.card - 1) := by
  rw [degree_omit hx h0 h0, ← card_erase_of_mem hx]
  unfold degOn
  have h₁ := card_filter_le (R.erase x) (D.Adj x)
  have h₂ := card_filter_le (R.erase x) (fun y => D.Adj y x)
  omega

omit [DecidableEq V] in
lemma degree_one {C : Finset V} {x a : V}
    (h : ∀ z ∈ C, z ≠ a → ¬ D.Adj x z ∧ ¬ D.Adj z x) :
    degOn D C x ≤ 2 := by
  have h₁ : C.filter (D.Adj x) ⊆ {a} := by
    intro z hz
    obtain ⟨hm, he⟩ := mem_filter.mp hz
    exact mem_singleton.mpr (by_contra fun hn => (h z hm hn).1 he)
  have h₂ : C.filter (fun y => D.Adj y x) ⊆ {a} := by
    intro z hz
    obtain ⟨hm, he⟩ := mem_filter.mp hz
    exact mem_singleton.mpr (by_contra fun hn => (h z hm hn).2 he)
  have h₃ := card_le_card h₁
  have h₄ := card_le_card h₂
  rw [card_singleton] at h₃ h₄
  unfold degOn
  omega

omit [DecidableRel D.Adj] in
lemma circuit_succ {c : List V} {x : V} (hc : Circuit D c) (hx : x ∈ c.toFinset) :
    ∃ y ∈ c.toFinset, D.Adj x y := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hx)
  cases r with
  | nil =>
    obtain ⟨_, _, a, b, ha, hb, he⟩ := hc
    rw [List.getLast?_append_cons] at hb
    simp at hb
    subst b
    exact ⟨a, List.mem_toFinset.mpr (List.mem_of_head? ha), he⟩
  | cons y r =>
    exact ⟨y, by simp, (List.isChain_cons_cons.mp hc.2.1.right_of_append).1⟩

lemma bypass_exists {S : Finset V} {c : List V} (hD : Good D S)
    (hc : Circuit D c) (hs : c.toFinset ⊆ S)
    (hsmall : c.length < S.card) :
    ∃ a ∈ c.toFinset, ∃ b ∈ c.toFinset, a ≠ b ∧ Link D (S \ c.toFinset) a b := by
  classical
  let C := c.toFinset
  let R := S \ C
  have hC : C.card = c.length := by
    rw [List.card_toFinset, List.dedup_eq_self.mpr hc.1]
  have hr : R.card = S.card - C.card := card_sdiff_of_subset hs
  have hne : R.Nonempty := card_pos.mp (by omega)
  obtain ⟨q, hq⟩ := hne
  obtain ⟨a₀, t, ha₀, _, _⟩ := hc.2.2
  have ha₀' : a₀ ∈ C := List.mem_toFinset.mpr (List.mem_of_head? ha₀)
  obtain ⟨a, ha, x, hx, hax, _⟩ :=
    path_cut (hD.strong a₀ (hs ha₀') q (mem_sdiff.mp hq).1) ha₀' (mem_sdiff.mp hq).2
  obtain ⟨y, hy, b, hb, hxy, hyb⟩ :=
    path_cut_back (hD.strong x (mem_sdiff.mp hx).1 a (hs ha)) (mem_sdiff.mp hx).2 ha
  by_contra hn
  have forbid : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ Link D R u v :=
    fun u hu v hv huv h => hn ⟨u, hu, v, hv, huv, h⟩
  have he : a = b := by
    by_contra hab
    exact forbid a ha b hb hab ⟨x, hx, y, hy, hax, hxy, hyb⟩
  subst b
  obtain ⟨z, hz, haz⟩ := circuit_succ hc ha
  have hza : z ≠ a := by intro e; exact hD.loopless a (e ▸ haz)
  have hno : ∀ v ∈ C, v ≠ a → ¬ D.Adj x v ∧ ¬ D.Adj v x := by
    intro v hv hva
    exact ⟨fun h => forbid a ha v hv hva.symm (link_from hx hax h),
      fun h => forbid v hv a ha hva ⟨x, hx, y, hy, h, hxy, hyb⟩⟩
  have hxz := hno z hz hza
  have hzx : z ≠ x := by
    intro e
    exact (mem_sdiff.mp hx).2 (e ▸ hz)
  have hd1 := hD.heavy x (mem_sdiff.mp hx).1
    ⟨z, hs hz, hzx.symm, hxz.1, hxz.2, a, hs ha, .inl ⟨hax, haz⟩⟩
  have hd2 := hD.heavy z (hs hz)
    ⟨x, (mem_sdiff.mp hx).1, hzx, hxz.2, hxz.1, a, hs ha, .inl ⟨haz, hax⟩⟩
  have hsep : ∀ w ∈ R, (¬ D.Adj x w ∨ ¬ D.Adj w z) ∧ (¬ D.Adj z w ∨ ¬ D.Adj w x) := by
    intro w hw
    constructor
    · by_cases h : D.Adj x w
      · exact .inr (fun e => forbid a ha z hz hza.symm (link_in hx hw hax h e))
      · exact .inl h
    · by_cases h : D.Adj z w
      · exact .inr (fun e => forbid z hz a ha hza ⟨w, hw, y, hy, h, on_prepend hw e hxy, hyb⟩)
      · exact .inl h
  have hd3 := degree_except hx hxz.1 hxz.2 (hD.loopless x) hsep
  change degOn D R x + degOn D R z ≤ 2 * (R.card - 1) at hd3
  have hd4 := degree_one hno
  have hd5 := degree_cap hz (hD.loopless z)
  change degOn D C z ≤ 2 * (C.card - 1) at hd5
  have hsplit : S = C ∪ R := (union_sdiff_of_subset hs).symm
  have hdis : Disjoint C R := disjoint_sdiff
  rw [hsplit, split_degree hdis] at hd1 hd2
  rw [card_union_of_disjoint hdis] at hd1 hd2
  have hp : 0 < C.card := card_pos.mpr ⟨a, ha⟩
  have hq' : 0 < R.card := card_pos.mpr ⟨q, hq⟩
  omega

def Across (D : Digraph V) (a b : V) (g : List V) : Prop :=
  (a :: (g ++ [b])).IsChain D.Adj

structure Gap (D : Digraph V) (C : Finset V) (b g : List V) (a z : V) : Prop where
  start : b.head? = some z
  finish : b.getLast? = some a
  diff : a ≠ z
  chain : b.IsChain D.Adj
  bridge : Across D a z g
  distinct : (b ++ g).Nodup
  support : (b ++ g).toFinset = C

section
omit [DecidableRel D.Adj]

omit [DecidableEq V] in
lemma circuit_iff {c : List V} :
    Circuit D c ↔ c ≠ [] ∧ c.Nodup ∧ c.IsChain D.Adj ∧
      ∀ x ∈ c.getLast?, ∀ y ∈ c.head?, D.Adj x y := by
  constructor
  · rintro ⟨hn, hc, y, x, hy, hx, he⟩
    refine ⟨by rintro rfl; simp at hy, hn, hc, ?_⟩
    simpa [hx, hy] using he
  · rintro ⟨hne, hn, hc, he⟩
    cases c with
    | nil => exact (hne rfl).elim
    | cons y r =>
      have ht := List.getLast?_eq_getLast_of_ne_nil hne
      exact ⟨hn, hc, y, _, rfl, ht, he _ (by rw [ht]; simp) y (by simp)⟩

omit [DecidableEq V] in
lemma circuit_turn {l r : List V} (hc : Circuit D (l ++ r)) : Circuit D (r ++ l) := by
  by_cases hl : l = []
  · simpa [hl] using hc
  by_cases hr : r = []
  · simpa [hr] using hc
  obtain ⟨_, hn, hch, he⟩ := circuit_iff.mp hc
  have he' := (List.isChain_append.mp hch).2.2
  rw [List.getLast?_append_of_ne_nil _ hr, List.head?_append_of_ne_nil _ hl] at he
  refine circuit_iff.mpr ⟨by simp [hr], List.nodup_append_comm.mp hn,
    hch.right_of_append.append hch.left_of_append he, ?_⟩
  rw [List.getLast?_append_of_ne_nil _ hl, List.head?_append_of_ne_nil _ hr]
  exact he'

lemma across_turn {b g : List V} {a z : V}
    (hb : b.head? = some z) (ht : b.getLast? = some a) :
    Circuit D (b ++ g) ↔ (b ++ g).Nodup ∧ b.IsChain D.Adj ∧ Across D a z g := by
  have hne : b ≠ [] := by rintro rfl; simp at hb
  rw [circuit_iff, List.head?_append_of_ne_nil _ hne, hb]
  cases g with
  | nil =>
    rw [List.append_nil, ht]
    simp [Across, hne]
  | cons x g =>
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rw [List.isChain_append, ht]
    change _ ↔ _ ∧ _ ∧ (a :: x :: (g ++ [z])).IsChain D.Adj
    rw [List.isChain_cons_cons, ← List.cons_append, List.isChain_append]
    constructor
    · rintro ⟨_, hn, ⟨hc, hg, ha⟩, he⟩
      exact ⟨hn, hc, ha a (by simp) x (by simp), hg, List.isChain_singleton _,
        fun u hu v hv => by simp at hv; subst v; exact he u hu z (by simp)⟩
    · rintro ⟨hn, hc, ha, hg, _, he⟩
      refine ⟨by simp, hn, ⟨hc, hg, by simpa using ha⟩, ?_⟩
      intro u hu v hv
      simp at hv
      subst v
      exact he u hu z (by simp)

lemma gap_of_circuit {C : Finset V} {b g : List V} {a z : V}
    (hc : Circuit D (b ++ g)) (he : (b ++ g).toFinset = C)
    (hb : b.head? = some z) (ht : b.getLast? = some a) (hd : a ≠ z) : Gap D C b g a z := by
  obtain ⟨hn, hch, hbr⟩ := (across_turn hb ht).mp hc
  exact ⟨hb, ht, hd, hch, hbr, hn, he⟩

lemma gap_circuit {C : Finset V} {b g : List V} {a z : V}
    (h : Gap D C b g a z) : Circuit D (b ++ g) :=
  (across_turn h.start h.finish).mpr ⟨h.distinct, h.chain, h.bridge⟩

lemma from_vertex {C : Finset V} {c : List V} {z : V}
    (hc : Circuit D c) (he : c.toFinset = C) (hz : z ∈ C) :
    ∃ r, Circuit D (z :: r) ∧ (z :: r).toFinset = C := by
  rw [← he] at hz
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hz)
  refine ⟨r ++ l, circuit_turn hc, ?_⟩
  rw [← List.cons_append, List.toFinset_append, union_comm, ← List.toFinset_append, he]

lemma split_gap {C : Finset V} {c : List V} {a z : V}
    (hc : Circuit D c) (he : c.toFinset = C) (ha : a ∈ C) (hz : z ∈ C) (hne : a ≠ z) :
    ∃ b g, Gap D C b g a z := by
  obtain ⟨r, hr, hrc⟩ := from_vertex hc he hz
  rw [← hrc] at ha
  have hmem := (List.mem_cons.mp (List.mem_toFinset.mp ha)).resolve_left hne
  obtain ⟨l, g, rfl⟩ := List.append_of_mem hmem
  rw [show z :: (l ++ a :: g) = (z :: l ++ [a]) ++ g by simp] at hr hrc
  exact ⟨_, _, gap_of_circuit hr hrc rfl (by rw [List.getLast?_append_cons]; rfl) hne⟩

lemma narrow_gap {C : Finset V} {b g : List V} {a z v : V}
    (h : Gap D C b g a z) (hv : v ∈ g) :
    (∃ b' g', Gap D C b' g' a v ∧ g'.length < g.length) ∧
    (∃ b' g', Gap D C b' g' v z ∧ g'.length < g.length) := by
  have hd := h.distinct.disjoint
  have h₁ : a ≠ v := fun he => hd (List.mem_of_getLast? h.finish) (he ▸ hv)
  have h₂ : v ≠ z := fun he => hd (List.mem_of_head? h.start) (he ▸ hv)
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hv
  have hc := gap_circuit h
  have hbne : b ≠ [] := by
    intro he
    have := h.start
    simp [he] at this
  constructor
  · rw [← List.append_assoc] at hc
    have hturn := circuit_turn hc
    rw [← List.append_assoc] at hturn
    refine ⟨v :: r ++ b, l, gap_of_circuit hturn ?_ rfl
      (by rw [List.getLast?_append_of_ne_nil _ hbne]; exact h.finish) h₁, by simp⟩
    rw [List.append_assoc, List.toFinset_append, union_comm, ← List.toFinset_append,
      List.append_assoc, h.support]
  · rw [show b ++ (l ++ v :: r) = (b ++ l ++ [v]) ++ r by simp] at hc
    refine ⟨b ++ l ++ [v], r, gap_of_circuit hc ?_ ?_ (by rw [List.getLast?_append_cons]; rfl) h₂, by simp; omega⟩
    · rw [show (b ++ l ++ [v]) ++ r = b ++ (l ++ v :: r) by simp, h.support]
    · rw [List.append_assoc, List.head?_append_of_ne_nil _ hbne]
      exact h.start

end

lemma min_gap {S : Finset V} {c : List V} (hD : Good D S)
    (hc : Circuit D c) (hs : c.toFinset ⊆ S) (hsmall : c.length < S.card) :
    ∃ b g a z, Gap D c.toFinset b g a z ∧ Link D (S \ c.toFinset) a z ∧
      ∀ b' g' a' z', Gap D c.toFinset b' g' a' z' →
        Link D (S \ c.toFinset) a' z' → g.length ≤ g'.length := by
  classical
  let P := fun n : ℕ => ∃ b g a z, Gap D c.toFinset b g a z ∧
    Link D (S \ c.toFinset) a z ∧ g.length = n
  have h : ∃ n, P n := by
    obtain ⟨a, ha, z, hz, he, hl⟩ := bypass_exists hD hc hs hsmall
    obtain ⟨b, g, hg⟩ := split_gap hc rfl ha hz he
    exact ⟨g.length, b, g, a, z, hg, hl, rfl⟩
  obtain ⟨b, g, a, z, hg, hl, hn⟩ := Nat.find_spec h
  refine ⟨b, g, a, z, hg, hl, ?_⟩
  intro b' g' a' z' hg' hl'
  rw [hn]
  exact Nat.find_min' h ⟨b', g', a', z', hg', hl', rfl⟩

def MinimalGap (D : Digraph V) (C R : Finset V) (g : List V) : Prop :=
  ∀ b' g' a' z', Gap D C b' g' a' z' → Link D R a' z' → g.length ≤ g'.length

lemma gap_separation {C R : Finset V} {b g : List V} {a z x y v : V}
    (h : Gap D C b g a z) (hmin : MinimalGap D C R g)
    (hx : x ∈ R) (hy : y ∈ R) (hax : D.Adj a x)
    (hxy : On D R x y) (hyz : D.Adj y z) (hv : v ∈ g) :
    (¬ D.Adj x v ∧ ¬ D.Adj v x) ∧
    ∀ w ∈ R, (¬ D.Adj x w ∨ ¬ D.Adj w v) ∧ (¬ D.Adj v w ∨ ¬ D.Adj w x) := by
  obtain ⟨⟨b₁, g₁, hg₁, h₁⟩, ⟨b₂, g₂, hg₂, h₂⟩⟩ := narrow_gap h hv
  have left : ¬ Link D R a v := fun hl => h₁.not_ge (hmin b₁ g₁ a v hg₁ hl)
  have right : ¬ Link D R v z := fun hl => h₂.not_ge (hmin b₂ g₂ v z hg₂ hl)
  refine ⟨⟨fun e => left (link_from hx hax e),
    fun e => right ⟨x, hx, y, hy, e, hxy, hyz⟩⟩, ?_⟩
  intro w hw
  constructor
  · by_cases he : D.Adj x w
    · exact .inr (fun e => left (link_in hx hw hax he e))
    · exact .inl he
  · by_cases he : D.Adj v w
    · exact .inr (fun e => right ⟨w, hw, y, hy, he, on_prepend hw e hxy, hyz⟩)
    · exact .inl he

lemma gap_packed {S C : Finset V} {b g : List V} {a z x y : V}
    (hD : Good D S) (hC : C ⊆ S) (h : Gap D C b g a z)
    (hmin : MinimalGap D C (S \ C) g)
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hax : D.Adj a x)
    (hxy : On D (S \ C) x y) (hyz : D.Adj y z)
    (hno : ∀ u v, Slot b u v → D.Adj u x → ¬ D.Adj x v) :
    Packed D b g := by
  have hbe : b.toFinset ∪ g.toFinset = C := by rw [← List.toFinset_append, h.support]
  have hbs : b.toFinset ⊆ S := by rw [← hbe] at hC; exact subset_union_left.trans hC
  have hgs : g.toFinset ⊆ S := by rw [← hbe] at hC; exact subset_union_right.trans hC
  have hd : Disjoint b.toFinset g.toFinset := by
    rw [disjoint_left]
    exact fun v hv hw => h.distinct.disjoint (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hw)
  have hgc : g.IsChain D.Adj := (List.isChain_append.mp (gap_circuit h).2.1).2.1
  have hstart : ∀ v ∈ g, ∀ u ∈ b.getLast?, D.Adj u v → S.card ≤ degOn D S v := by
    intro v hv u hu he
    rw [h.finish] at hu
    simp at hu
    subst u
    have hv' := List.mem_toFinset.mpr hv
    have hvC : v ∈ C := hbe ▸ mem_union_right b.toFinset hv'
    have hn : v ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ hvC)
    have hsep := (gap_separation h hmin hx hy hax hxy hyz hv).1
    exact hD.heavy v (hgs hv') ⟨x, (mem_sdiff.mp hx).1, hn, hsep.2, hsep.1,
      a, hbs (List.mem_toFinset.mpr (List.mem_of_getLast? h.finish)), .inl ⟨he, hax⟩⟩
  refine pack_gap hD h.distinct.of_append_left h.chain hbs hgc hgs hd ?_ hstart ?_
  · intro v hv hheavy
    have hv' := List.mem_toFinset.mpr hv
    have hsep := gap_separation h hmin hx hy hax hxy hyz hv
    have hdx : S.card ≤ degOn D S x := by
      cases g with
      | nil => simp at hv
      | cons u g =>
        have hm : u ∈ u :: g := by simp
        have hu := List.mem_toFinset.mpr hm
        have hn : x ≠ u := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ (hbe ▸ mem_union_right b.toFinset hu))
        have hsep' := (gap_separation h hmin hx hy hax hxy hyz hm).1
        exact hD.heavy x (mem_sdiff.mp hx).1 ⟨u, hgs hu, hn, hsep'.1, hsep'.2, a,
          hbs (List.mem_toFinset.mpr (List.mem_of_getLast? h.finish)),
          .inl ⟨hax, (List.isChain_cons_cons.mp h.bridge).1⟩⟩
    have hpos := card_pos.mpr ⟨v, hv'⟩
    have hposR := card_pos.mpr ⟨x, hx⟩
    have hR := degree_except hx hsep.1.1 hsep.1.2 (hD.loopless x) hsep.2
    have hV := degree_cap hv' (hD.loopless v)
    have hX : degOn D g.toFinset x = 0 := by
      unfold degOn
      rw [card_filter_eq_zero_iff.mpr (fun z hz =>
          (gap_separation h hmin hx hy hax hxy hyz (List.mem_toFinset.mp hz)).1.1),
        card_filter_eq_zero_iff.mpr (fun z hz =>
          (gap_separation h hmin hx hy hax hxy hyz (List.mem_toFinset.mp hz)).1.2)]
    have hb := slot_bound h.distinct.of_append_left hno
    have hc : S = C ∪ (S \ C) := (union_sdiff_of_subset hC).symm
    have hs' : S = (b.toFinset ∪ g.toFinset) ∪ (S \ C) := by rw [hbe]; exact hc
    have hdis : Disjoint (b.toFinset ∪ g.toFinset) (S \ C) := by rw [hbe]; exact disjoint_sdiff
    rw [hs', split_degree hdis, card_union_of_disjoint hdis,
      split_degree hd, card_union_of_disjoint hd] at hdx hheavy
    have hcard : b.toFinset.card = b.length := by
      rw [List.card_toFinset, List.dedup_eq_self.mpr h.distinct.of_append_left]
    omega
  · intro v hv
    apply hstart v (List.mem_of_mem_head? hv) a (by rw [h.finish]; simp)
    have hbr := h.bridge
    cases g with
    | nil => simp at hv
    | cons u g =>
      simp at hv
      subst v
      exact (List.isChain_cons_cons.mp hbr).1

section
omit [DecidableRel D.Adj]

lemma join_cycle {b p : List V} {a z : V}
    (hb : b.Nodup) (hch : b.IsChain D.Adj)
    (hb₀ : b.head? = some z) (hb₁ : b.getLast? = some a)
    (hp : p.Nodup) (hdis : Disjoint b.toFinset p.toFinset)
    (ha : Across D a z p) : Circuit D (b ++ p) := by
  apply (across_turn hb₀ hb₁).mpr
  exact ⟨hb.append hp (fun _ hx hy =>
    disjoint_left.mp hdis (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)), hch, ha⟩

lemma one_more {C : Finset V} {b g : List V} {a z x : V} (h : Gap D C b g a z)
    (hx : x ∉ C) (hs : ∃ u v, Slot b u v ∧ D.Adj u x ∧ D.Adj x v) :
    ∃ q : List V, Circuit D q ∧ q.toFinset = insert x C := by
  obtain ⟨u, v, he, hu, hv⟩ := hs
  obtain ⟨t, ht, hhead, hlast, _, hch⟩ := keep_slot (D := D) (p := [x]) he
  have hn : (t ++ g).Nodup := by
    have hp : (t ++ g).Perm (x :: (b ++ g)) := by
      refine (ht.append_right g).trans ?_
      simpa only [List.append_assoc, List.singleton_append] using
        (List.perm_middle (a := x) (l₁ := b) (l₂ := g))
    exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun e => hx (h.support ▸ List.mem_toFinset.mpr e),
      h.distinct⟩)
  refine ⟨t ++ g, (across_turn (hhead.trans h.start) (hlast.trans h.finish)).mpr
    ⟨hn, hch h.chain (List.isChain_singleton _) (by simpa using hu) (by simpa using hv), h.bridge⟩, ?_⟩
  rw [List.toFinset_append, List.toFinset_eq_of_perm _ _ ht, List.toFinset_append, ← h.support,
    List.toFinset_append]
  ext w
  simp

lemma packed_cycle {C : Finset V} {b g p : List V} {a z : V}
    (h : Gap D C b g a z) (hp : p.Nodup) (hd : Disjoint C p.toFinset)
    (ha : Across D a z p) (hg : Packed D b g) :
    ∃ q : List V, Circuit D q ∧ q.toFinset = C ∪ p.toFinset := by
  obtain ⟨t, ht, htch, hhead, hlast⟩ := weave h.chain
    (gap_circuit h).2.1.right_of_append hg
  have hs := (List.toFinset_eq_of_perm _ _ ht).trans h.support
  refine ⟨t ++ p, join_cycle (ht.nodup_iff.mpr h.distinct) htch
    (hhead.trans h.start) (hlast.trans h.finish) hp (hs ▸ hd) ha, ?_⟩
  rw [List.toFinset_append, hs]

lemma bypass_path {R : Finset V} {a z : V} (h : Link D R a z) :
    ∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.toFinset ⊆ R ∧ Across D a z p := by
  obtain ⟨x, _, y, _, hax, ⟨p, hh, ht, hn, hc, hs⟩, hyz⟩ := h
  have hne : p ≠ [] := by rintro rfl; simp at hh
  refine ⟨p, hne, hn, hs, ?_⟩
  unfold Across
  exact (hc.append (List.isChain_singleton _) (by simpa [ht] using hyz)).cons
    (by simpa [List.head?_append_of_ne_nil _ hne, hh] using hax)

end

lemma gap_extension {S C : Finset V} {b g p : List V} {a z : V}
    (hD : Good D S) (hC : C ⊆ S) (h : Gap D C b g a z)
    (hmin : MinimalGap D C (S \ C) g)
    (hp : p.Nodup) (hne : p ≠ []) (hps : p.toFinset ⊆ S \ C)
    (ha : Across D a z p)
    (hno : ∀ x ∈ p.head?, ∀ u v, Slot b u v → D.Adj u x → ¬ D.Adj x v) :
    ∃ q : List V, Circuit D q ∧ q.toFinset = C ∪ p.toFinset := by
  have hh := List.head?_eq_some_head hne
  have ht := List.getLast?_eq_getLast_of_ne_nil hne
  obtain ⟨hhead, hch⟩ := List.isChain_cons.mp ha
  obtain ⟨hc, _, hlast⟩ := List.isChain_append.mp hch
  have hax := hhead (p.head hne) (by rw [List.head?_append_of_ne_nil _ hne, hh]; simp)
  have hyz := hlast (p.getLast hne) (by rw [ht]; simp) z (by simp)
  have hx := hps (List.mem_toFinset.mpr (List.mem_of_head? hh))
  have hy := hps (List.mem_toFinset.mpr (List.mem_of_getLast? ht))
  have hpack := gap_packed hD hC h hmin hx hy hax ⟨p, hh, ht, hp, hc, hps⟩ hyz
    (hno _ (by rw [hh]; simp))
  exact packed_cycle h hp (disjoint_sdiff.mono_right hps) ha hpack

lemma circuit_start {S : Finset V} (hD : Good D S) (hn : 2 ≤ S.card) :
    ∃ c : List V, Circuit D c ∧ c.toFinset ⊆ S := by
  obtain ⟨a, ha, z, hz, hne⟩ := one_lt_card.mp hn
  obtain ⟨p, hh, ht, _, hc, hs⟩ := hD.strong a ha z hz
  cases p with
  | nil => simp at hh
  | cons u p =>
    simp at hh
    subst u
    cases p with
    | nil =>
      simp at ht
      exact (hne ht).elim
    | cons x p =>
      have hx := hs (List.mem_toFinset.mpr (show x ∈ a :: x :: p by simp))
      obtain ⟨q, qh, qt, qn, qc, qs⟩ := hD.strong x hx a ha
      exact ⟨q, ⟨qn, qc, x, a, qh, qt, (List.isChain_cons_cons.mp hc).1⟩, qs⟩

omit [DecidableRel D.Adj] in
lemma longest {S : Finset V} (P : List V → Prop)
    (hP : ∃ c : List V, Circuit D c ∧ c.toFinset ⊆ S ∧ P c) :
    ∃ c : List V, Circuit D c ∧ c.toFinset ⊆ S ∧ P c ∧
      ∀ q : List V, Circuit D q → q.toFinset ⊆ S → P q → q.length ≤ c.length := by
  classical
  have h : ∃ n, ∃ c : List V, Circuit D c ∧ c.toFinset ⊆ S ∧ P c ∧ S.card - c.length = n := by
    obtain ⟨c, hc, hs, hp⟩ := hP
    exact ⟨_, c, hc, hs, hp, rfl⟩
  obtain ⟨c, hc, hs, hp, hn⟩ := Nat.find_spec h
  refine ⟨c, hc, hs, hp, ?_⟩
  intro q hq hqs hqp
  have hmin := Nat.find_min' h ⟨q, hq, hqs, hqp, rfl⟩
  have hlen := card_le_card hqs
  rw [List.card_toFinset, List.dedup_eq_self.mpr hq.1] at hlen
  omega

lemma hamilton {S : Finset V} (hD : Good D S) (hn : 2 ≤ S.card) :
    ∃ c : List V, Circuit D c ∧ c.toFinset = S := by
  obtain ⟨c, hc, hs, _, hmax⟩ := longest (S := S) (fun _ => True) (by
    obtain ⟨c, hc, hs⟩ := circuit_start hD hn
    exact ⟨c, hc, hs, trivial⟩)
  refine ⟨c, hc, ?_⟩
  by_contra he
  have hsmall := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)
  rw [List.card_toFinset, List.dedup_eq_self.mpr hc.1] at hsmall
  obtain ⟨b, g, a, z, hg, hl, hm⟩ := min_gap hD hc hs hsmall
  have hno : ∀ x ∉ c.toFinset, x ∈ S → ∀ u v, Slot b u v → D.Adj u x → ¬ D.Adj x v := by
    intro x hx hxs u v huv hu hv
    obtain ⟨q, hq, hqe⟩ := one_more hg hx ⟨u, v, huv, hu, hv⟩
    have hle := hmax q hq (hqe ▸ insert_subset hxs hs) trivial
    have hcard := congrArg Finset.card hqe
    rw [card_insert_of_notMem hx, List.card_toFinset, List.card_toFinset,
      List.dedup_eq_self.mpr hq.1, List.dedup_eq_self.mpr hc.1] at hcard
    omega
  obtain ⟨p, hne, hp, hps, ha⟩ := bypass_path hl
  obtain ⟨q, hq, hqe⟩ := gap_extension hD hs hg hm hp hne hps ha (fun x hx =>
    hno x (mem_sdiff.mp (hps (List.mem_toFinset.mpr (List.mem_of_mem_head? hx)))).2
      (mem_sdiff.mp (hps (List.mem_toFinset.mpr (List.mem_of_mem_head? hx)))).1)
  have hle := hmax q hq (hqe ▸ union_subset hs (hps.trans sdiff_subset)) trivial
  have hcard := congrArg Finset.card hqe
  rw [card_union_of_disjoint (disjoint_sdiff.mono_right hps), List.card_toFinset,
    List.card_toFinset, List.card_toFinset, List.dedup_eq_self.mpr hq.1,
    List.dedup_eq_self.mpr hc.1, List.dedup_eq_self.mpr hp] at hcard
  have hpos := List.length_pos_iff.mpr hne
  omega

def Blocked (D : Digraph V) (S C : Finset V) : Prop :=
  ∀ q : List V, Circuit D q → q.toFinset ⊆ S → C.card < q.length → S.card ≤ q.length

omit [DecidableRel D.Adj] in
lemma proper_slot {S C : Finset V} {b g : List V} {a z x : V}
    (h : Gap D C b g a z) (hC : C ⊆ S) (hmax : Blocked D S C)
    (hsize : C.card + 2 ≤ S.card) (hx : x ∈ S \ C) :
    ∀ u v, Slot b u v → D.Adj u x → ¬ D.Adj x v := by
  intro u v huv hu hv
  obtain ⟨q, hq, he⟩ := one_more h (mem_sdiff.mp hx).2 ⟨u, v, huv, hu, hv⟩
  have hs : q.toFinset ⊆ S := by rw [he]; exact insert_subset (mem_sdiff.mp hx).1 hC
  have hcard := congrArg Finset.card he
  rw [card_insert_of_notMem (mem_sdiff.mp hx).2, List.card_toFinset,
    List.dedup_eq_self.mpr hq.1] at hcard
  have := hmax q hq hs (by omega)
  omega

lemma covering {S C : Finset V} {b g p : List V} {a z : V}
    (hD : Good D S) (hC : C ⊆ S) (h : Gap D C b g a z)
    (hmin : MinimalGap D C (S \ C) g) (hmax : Blocked D S C)
    (hsize : C.card + 2 ≤ S.card)
    (hp : p.Nodup) (hne : p ≠ []) (hps : p.toFinset ⊆ S \ C)
    (ha : Across D a z p) : p.toFinset = S \ C := by
  have hno : ∀ x ∈ p.head?, ∀ u v, Slot b u v → D.Adj u x → ¬ D.Adj x v :=
    fun x hx => proper_slot h hC hmax hsize
      (hps (List.mem_toFinset.mpr (List.mem_of_mem_head? hx)))
  obtain ⟨q, hq, he⟩ := gap_extension hD hC h hmin hp hne hps ha hno
  have hs : q.toFinset ⊆ S := by rw [he]; exact union_subset hC (hps.trans sdiff_subset)
  have hcard := congrArg Finset.card he
  rw [card_union_of_disjoint (disjoint_sdiff.mono_right hps), List.card_toFinset,
    List.card_toFinset, List.dedup_eq_self.mpr hq.1, List.dedup_eq_self.mpr hp] at hcard
  have hpos := List.length_pos_iff.mpr hne
  have hlarge := hmax q hq hs (by omega)
  apply eq_of_subset_of_card_le hps
  rw [card_sdiff_of_subset hC, List.card_toFinset, List.dedup_eq_self.mpr hp]
  omega

lemma shortcut_bound {R : Finset V} {x y : V}
    (hx : x ∈ R) (h0 : ¬ D.Adj x x)
    (hone : ∀ w ∈ R, D.Adj x w → w = y) : degOn D R x ≤ R.card := by
  have h₁ : R.filter (D.Adj x) ⊆ {y} := by
    intro w hw
    obtain ⟨hm, he⟩ := mem_filter.mp hw
    exact mem_singleton.mpr (hone w hm he)
  have h₂ : R.filter (fun w => D.Adj w x) ⊆ R.erase x := by
    intro w hw
    obtain ⟨hm, he⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨fun e => h0 (e ▸ he), hm⟩
  have h₃ := card_le_card h₁
  have h₄ := card_le_card h₂
  rw [card_singleton] at h₃
  rw [card_erase_of_mem hx] at h₄
  have hpos := card_pos.mpr ⟨x, hx⟩
  unfold degOn
  omega

omit [DecidableRel D.Adj] in
lemma cut_short {p : List V} {x y a z : V}
    (hp : (x :: y :: p).Nodup) (ha : Across D a z (x :: y :: p))
    (h : ∀ r : List V, r ≠ [] → r.Nodup → r.toFinset ⊆ (x :: y :: p).toFinset →
      Across D a z r → r.toFinset = (x :: y :: p).toFinset) :
    ∀ w ∈ p, ¬ D.Adj x w := by
  intro w hw he
  obtain ⟨l, t, rfl⟩ := List.append_of_mem hw
  obtain ⟨hx, hn⟩ := List.nodup_cons.mp hp
  obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
  have hnd : (x :: w :: t).Nodup :=
    List.nodup_cons.mpr ⟨fun e => hx (List.mem_cons_of_mem _ (List.mem_append_right _ e)),
      hn.of_append_right⟩
  have hsub : (x :: w :: t).toFinset ⊆ (x :: y :: (l ++ w :: t)).toFinset := by
    intro v hv
    rw [List.mem_toFinset] at hv ⊢
    exact (List.mem_cons.mp hv).elim (fun e => List.mem_cons.mpr (.inl e))
      (fun e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ e)))
  have hch : Across D a z (x :: w :: t) := by
    have hax := (List.isChain_cons_cons.mp ha).1
    have htail := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp ha).2).2
    change (y :: ((l ++ w :: t) ++ [z])).IsChain D.Adj at htail
    have htail := (List.isChain_cons.mp htail).2
    rw [List.append_assoc] at htail
    exact List.isChain_cons_cons.mpr ⟨hax, List.isChain_cons_cons.mpr
      ⟨he, htail.right_of_append⟩⟩
  have heq := h _ (by simp) hnd hsub hch
  have hmem : y ∈ (x :: w :: t).toFinset := by rw [heq]; simp
  rcases List.mem_cons.mp (List.mem_toFinset.mp hmem) with e | e
  · exact hx (List.mem_cons.mpr (.inl e.symm))
  · exact hy (List.mem_append_right _ e)

lemma spanning_degree {S C : Finset V} {b g p : List V} {a z x : V}
    (hD : Good D S) (hC : C ⊆ S) (h : Gap D C b g a z)
    (hmin : MinimalGap D C (S \ C) g) (hmax : Blocked D S C)
    (hsize : C.card + 3 ≤ S.card)
    (hp : p.Nodup) (hne : p ≠ []) (hps : p.toFinset ⊆ S \ C)
    (ha : Across D a z p) (hh : p.head? = some x) :
    degOn D (S \ C) x ≤ (S \ C).card ∧ ¬ D.Adj x z := by
  have hall := covering hD hC h hmin hmax (by omega) hp hne hps ha
  have hcard := congrArg Finset.card hall
  rw [List.card_toFinset, List.dedup_eq_self.mpr hp, card_sdiff_of_subset hC] at hcard
  have hx := hps (List.mem_toFinset.mpr (List.mem_of_head? hh))
  cases p with
  | nil => exact (hne rfl).elim
  | cons u p =>
    simp at hh
    subst u
    cases p with
    | nil => simp at hcard; omega
    | cons y p =>
      have hax : D.Adj a x := (List.isChain_cons_cons.mp ha).1
      constructor
      · apply shortcut_bound hx (hD.loopless x) (y := y)
        intro w hw he
        rw [← hall] at hw
        rcases List.mem_cons.mp (List.mem_toFinset.mp hw) with e | e
        · exact (hD.loopless x (e ▸ he)).elim
        rcases List.mem_cons.mp e with e | e
        · exact e
        have hn := cut_short hp ha (fun r hr hn hs hc =>
          (covering hD hC h hmin hmax (by omega) hn hr (hs.trans hps) hc).trans hall.symm)
        exact (hn w e he).elim
      · intro he
        have hs : [x].toFinset ⊆ S \ C := by simpa using hx
        have hch : Across D a z [x] := List.isChain_cons_cons.mpr ⟨hax, List.isChain_pair.mpr he⟩
        have hsm := covering hD hC h hmin hmax (by omega) (by simp) (by simp) hs hch
        have h1 := congrArg Finset.card hsm
        rw [card_sdiff_of_subset hC] at h1
        simp at h1
        omega

lemma gap_empty {S C : Finset V} {b g : List V} {a z : V}
    (hD : Good D S) (hC : C ⊆ S) (h : Gap D C b g a z)
    (hmin : MinimalGap D C (S \ C) g) (hmax : Blocked D S C)
    (hsize : C.card + 3 ≤ S.card) (hl : Link D (S \ C) a z) : g = [] := by
  obtain ⟨x, hx', y, hy, hax, ⟨p, hh, ht, hp, hc, hps⟩, hyz⟩ := hl
  have hxy : On D (S \ C) x y := ⟨p, hh, ht, hp, hc, hps⟩
  have hne : p ≠ [] := by rintro rfl; simp at hh
  have ha : Across D a z p := (hc.append (List.isChain_singleton _) (by simpa [ht] using hyz)).cons
    (by simpa [List.head?_append_of_ne_nil _ hne, hh] using hax)
  obtain ⟨hdeg, hnz⟩ := spanning_degree hD hC h hmin hmax hsize hp hne hps ha hh
  cases g with
  | nil => rfl
  | cons v g =>
    have hv : v ∈ v :: g := by simp
    have hsep := (gap_separation h hmin hx' hy hax hxy hyz hv).1
    have hbe : b.toFinset ∪ (v :: g).toFinset = C := by rw [← List.toFinset_append, h.support]
    have hvC : v ∈ C := by rw [← hbe]; simp
    have haC : a ∈ C := by
      rw [← hbe]
      exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_getLast? h.finish))
    have hheavy := hD.heavy x (mem_sdiff.mp hx').1 ⟨v, hC hvC,
      fun e => (mem_sdiff.mp hx').2 (e.symm ▸ hvC), hsep.1, hsep.2, a, hC haC,
      .inl ⟨hax, (List.isChain_cons_cons.mp h.bridge).1⟩⟩
    have hb := slot_bound_end h.distinct.of_append_left
      (proper_slot h hC hmax (by omega) hx') (.inr (by rw [h.start]; simpa using hnz))
    have hd : Disjoint b.toFinset (v :: g).toFinset := by
      rw [disjoint_left]
      exact fun w hw hv' => h.distinct.disjoint (List.mem_toFinset.mp hw) (List.mem_toFinset.mp hv')
    have hzero : degOn D (v :: g).toFinset x = 0 := by
      unfold degOn
      have sep := fun w (hw : w ∈ (v :: g).toFinset) => (gap_separation h hmin hx' hy hax hxy hyz
        (List.mem_toFinset.mp hw)).1
      rw [card_filter_eq_zero_iff.mpr (fun w hw => (sep w hw).1),
        card_filter_eq_zero_iff.mpr (fun w hw => (sep w hw).2)]
    have hcard := congrArg Finset.card hbe
    rw [card_union_of_disjoint hd, List.card_toFinset, List.dedup_eq_self.mpr h.distinct.of_append_left,
      List.card_toFinset, List.dedup_eq_self.mpr h.distinct.of_append_right, List.length_cons] at hcard
    have hs' : S = (b.toFinset ∪ (v :: g).toFinset) ∪ (S \ C) := by
      rw [hbe]; exact (union_sdiff_of_subset hC).symm
    have hdis : Disjoint (b.toFinset ∪ (v :: g).toFinset) (S \ C) := by rw [hbe]; exact disjoint_sdiff
    rw [hs', split_degree hdis, split_degree hd, hzero, card_union_of_disjoint hdis,
      card_union_of_disjoint hd, List.card_toFinset, List.dedup_eq_self.mpr h.distinct.of_append_left,
      List.card_toFinset, List.dedup_eq_self.mpr h.distinct.of_append_right, List.length_cons] at hheavy
    omega

def CircuitOn (D : Digraph V) (C : Finset V) : Prop :=
  ∃ c : List V, Circuit D c ∧ c.toFinset = C

def EdgeOn (D : Digraph V) (C : Finset V) (u v : V) : Prop :=
  ∃ r : List V, Circuit D (u :: v :: r) ∧ (u :: v :: r).toFinset = C

section
omit [DecidableRel D.Adj]

lemma slot_edge {c : List V} {u v : V} (hc : Circuit D c) (h : Slot c u v) :
    EdgeOn D c.toFinset u v := by
  obtain ⟨l, r, rfl⟩ := h
  refine ⟨r ++ l, circuit_turn hc, ?_⟩
  rw [← List.cons_append, ← List.cons_append, List.toFinset_append, union_comm, List.toFinset_append]

lemma closing_edge {c : List V} {u v : V} (hc : Circuit D c)
    (hu : c.getLast? = some u) (hv : c.head? = some v) (hne : u ≠ v) :
    EdgeOn D c.toFinset u v := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hu
  cases l with
  | nil =>
    simp at hv
    exact (hne hv).elim
  | cons w l =>
    simp at hv
    subst w
    refine ⟨l, circuit_turn hc, ?_⟩
    rw [show u :: v :: l = [u] ++ v :: l by rfl, List.toFinset_append,
      List.toFinset_append, union_comm]

end

lemma endpoint_bound {C : Finset V} {x u v : V} (h : EdgeOn D C u v)
    (hno : ∀ a b, EdgeOn D C a b → D.Adj a x → ¬ D.Adj x b) :
    degOn D C x ≤ C.card - 1 + (if D.Adj u x then 1 else 0) + (if D.Adj x v then 1 else 0) := by
  obtain ⟨r, hc, rfl⟩ := h
  have ht : Circuit D (v :: r ++ [u]) := circuit_turn (l := [u]) hc
  have he : (v :: r ++ [u]).toFinset = (u :: v :: r).toFinset := by
    rw [List.toFinset_append, union_comm, ← List.toFinset_append]
    rfl
  have hslot : ∀ a b, Slot (v :: r ++ [u]) a b → D.Adj a x → ¬ D.Adj x b :=
    fun a b hab => hno a b (he ▸ slot_edge ht hab)
  have hh : (v :: r ++ [u]).head? = some v := rfl
  have ha : (v :: r ++ [u]).getLast? = some u := by rw [List.getLast?_append_cons]; rfl
  have hb := slot_count ht.1 hh ha hslot
  rw [he] at hb
  rw [List.card_toFinset, List.dedup_eq_self.mpr hc.1]
  simp only [List.length_append, List.length_cons, List.length_nil] at hb ⊢
  omega

lemma cycle_bound {C : Finset V} {x : V} (h : CircuitOn D C) (h0 : ∀ a, ¬ D.Adj a a)
    (hno : ∀ u v, EdgeOn D C u v → D.Adj u x → ¬ D.Adj x v) :
    degOn D C x ≤ C.card := by
  obtain ⟨c, hc, rfl⟩ := h
  cases c with
  | nil => exact ((circuit_iff.mp hc).1 rfl).elim
  | cons u c =>
    cases c with
    | nil =>
      have he := (circuit_iff.mp hc).2.2.2 u (by simp) u (by simp)
      exact (h0 u he).elim
    | cons v r =>
      have he : EdgeOn D (u :: v :: r).toFinset u v := ⟨r, hc, rfl⟩
      have hb := endpoint_bound he hno
      have hpos : 0 < (u :: v :: r).toFinset.card := card_pos.mpr ⟨u, by simp⟩
      by_cases hu : D.Adj u x
      · rw [if_pos hu, if_neg (hno u v he hu)] at hb
        omega
      · rw [if_neg hu] at hb
        split at hb <;> omega

lemma cycle_tight {C : Finset V} {x : V} (h : CircuitOn D C)
    (hno : ∀ u v, EdgeOn D C u v → D.Adj u x → ¬ D.Adj x v)
    (he : C.card ≤ degOn D C x) :
    ∀ u v, EdgeOn D C u v → (D.Adj u x ↔ ¬ D.Adj x v) := by
  intro u v huv
  refine ⟨hno u v huv, ?_⟩
  intro hv
  by_contra hu
  have hb := endpoint_bound huv hno
  rw [if_neg hu, if_neg hv] at hb
  obtain ⟨r, _, er⟩ := huv
  have hpos : 0 < C.card := card_pos.mpr ⟨u, by rw [← er]; simp⟩
  omega

lemma no_insert {S C : Finset V} {x : V} (hD : Good D S) (hC : C ⊆ S)
    (hmax : Blocked D S C) (hsize : C.card + 2 ≤ S.card) (hx : x ∈ S \ C) :
    ∀ u v, EdgeOn D C u v → D.Adj u x → ¬ D.Adj x v := by
  intro u v huv hu hv
  obtain ⟨r, hc, er⟩ := huv
  have hn : x ∉ u :: v :: r := fun he =>
    (mem_sdiff.mp hx).2 (er ▸ List.mem_toFinset.mpr he)
  have hq : Circuit D (u :: x :: v :: r) := by
    obtain ⟨_, hnd, hch, he⟩ := circuit_iff.mp hc
    obtain ⟨hu', hv'⟩ := List.nodup_cons.mp hnd
    simp only [List.mem_cons, not_or] at hn
    obtain ⟨hx', hx''⟩ := hn
    have hn' : (u :: x :: v :: r).Nodup :=
      List.nodup_cons.mpr ⟨List.not_mem_cons_of_ne_of_not_mem (Ne.symm hx') hu',
        List.nodup_cons.mpr ⟨List.not_mem_cons_of_ne_of_not_mem hx''.1 hx''.2, hv'⟩⟩
    refine circuit_iff.mpr ⟨by simp, hn', List.isChain_cons_cons.mpr
      ⟨hu, List.isChain_cons_cons.mpr ⟨hv, (List.isChain_cons_cons.mp hch).2⟩⟩, ?_⟩
    simpa using he
  have hqe : (u :: x :: v :: r).toFinset = insert x C := by
    rw [← er]
    ext w
    simp
    tauto
  have hsub : (u :: x :: v :: r).toFinset ⊆ S := by
    rw [hqe]
    exact insert_subset (mem_sdiff.mp hx).1 hC
  have hcard := congrArg Finset.card hqe
  rw [card_insert_of_notMem (mem_sdiff.mp hx).2, List.card_toFinset,
    List.dedup_eq_self.mpr hq.1] at hcard
  have := hmax _ hq hsub (by omega)
  omega

lemma light_propagate {S C : Finset V} {x a : V} (hD : Good D S) (hC : C ⊆ S)
    (hmax : Blocked D S C) (hsize : C.card + 2 ≤ S.card) (hx : x ∈ S \ C)
    (h : CircuitOn D C) (hl : degOn D S x < S.card) (ha : a ∈ C) (he : D.Adj a x) :
    ∀ v ∈ C, D.Adj v x := by
  obtain ⟨c, hc, hr⟩ := h
  obtain ⟨r, hrc, hec⟩ := from_vertex hc hr ha
  intro v hv
  rw [← hec] at hv
  rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with e | hvr
  · exact e ▸ he
  obtain ⟨l, t, rfl⟩ := List.append_of_mem hvr
  have hsplit : a :: (l ++ v :: t) = (a :: l ++ [v]) ++ t := by simp
  rw [hsplit] at hrc hec
  let b := a :: l ++ [v]
  have hbs : b.toFinset ⊆ C := by
    rw [← hec]
    exact fun _ hw => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hw))
  have hb : x ∉ b := fun e => (mem_sdiff.mp hx).2 (hbs (List.mem_toFinset.mpr e))
  have hno : ∀ u w, Slot b u w → D.Adj u x → ¬ D.Adj x w := by
    intro u w huv
    obtain ⟨s, p, ep⟩ := huv
    have hs : Slot (b ++ t) u w := ⟨s, p ++ t, by rw [ep, List.append_assoc]; rfl⟩
    exact no_insert hD hC hmax hsize hx u w (hec ▸ slot_edge hrc hs)
  have hadj : ∀ u ∈ b, ∀ w ∈ b, D.Adj u x → D.Adj u w → w ≠ x → D.Adj w x ∨ D.Adj x w :=
    fun u hu w hw hux huw hne => (light_adj hD (mem_sdiff.mp hx).1
      (hC (hbs (List.mem_toFinset.mpr hw))) (hC (hbs (List.mem_toFinset.mpr hu)))
      hne.symm hl (.inl ⟨hux, huw⟩)).symm
  exact propagate hrc.2.1.left_of_append hb hadj hno (by simpa [b] using he) v (by change v ∈ ((a :: l) ++ [v]).getLast?; rw [List.getLast?_append_cons]; simp)

section
omit [DecidableRel D.Adj]

structure Cut (D : Digraph V) (C : Finset V) (v a z : V) (b : List V) : Prop where
  route : Circuit D (v :: b)
  support : (v :: b).toFinset = C
  start : b.head? = some z
  finish : b.getLast? = some a

lemma cut_at {C : Finset V} {v : V} (h : CircuitOn D C) (h0 : ∀ u, ¬ D.Adj u u)
    (hv : v ∈ C) : ∃ a z b, Cut D C v a z b := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨b, hb, hbc⟩ := from_vertex hc he hv
  have hne : b ≠ [] := by
    rintro rfl
    exact h0 v ((circuit_iff.mp hb).2.2.2 v (by simp) v (by simp))
  exact ⟨_, _, b, hb, hbc, List.head?_eq_some_head hne, List.getLast?_eq_getLast_of_ne_nil hne⟩

lemma cut_edges {C : Finset V} {v a z : V} {b : List V} (h : Cut D C v a z b) :
    EdgeOn D C a v ∧ EdgeOn D C v z := by
  have hne : a ≠ v := by
    intro e
    exact (List.nodup_cons.mp h.route.1).1 (e ▸ List.mem_of_getLast? h.finish)
  constructor
  · rw [← h.support]
    exact closing_edge h.route (by
      rw [List.getLast?_cons_of_ne_nil (by
        have := h.start
        rintro rfl
        simp at this), h.finish]) rfl hne
  · cases b with
    | nil => have he := h.start; simp at he
    | cons u r =>
      have he : u = z := by simpa using h.start
      subst u
      exact ⟨r, h.route, h.support⟩

lemma cut_replace {C : Finset V} {v a z : V} {b p : List V}
    (h : Cut D C v a z b) (hp : p.Nodup) (hd : Disjoint C p.toFinset)
    (he : Across D a z p) : Circuit D (b ++ p) ∧
      (b ++ p).toFinset = C.erase v ∪ p.toFinset := by
  obtain ⟨hv, hn⟩ := List.nodup_cons.mp h.route.1
  have hbe : b.toFinset = C.erase v := by
    rw [← h.support, List.toFinset_cons, erase_insert (by simpa using hv)]
  have hch := (List.isChain_cons.mp h.route.2.1).2
  exact ⟨join_cycle hn hch h.start h.finish hp (hd.mono_left (hbe ▸ erase_subset v C)) he,
    by rw [List.toFinset_append, hbe]⟩

lemma forbid_two {S C : Finset V} {v a z x y : V} {b : List V}
    (h : Cut D C v a z b) (hC : C ⊆ S) (hm : Blocked D S C) (hn : C.card + 2 ≤ S.card)
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hne : x ≠ y)
    (ha : D.Adj a x) (hxy : D.Adj x y) : ¬ D.Adj y z := by
  intro he
  have hp : [x, y].Nodup := by simp [hne]
  have hd : Disjoint C [x, y].toFinset := by
    rw [disjoint_left]
    intro u hu hv
    simp at hv
    rcases hv with rfl | rfl
    · exact (mem_sdiff.mp hx).2 hu
    · exact (mem_sdiff.mp hy).2 hu
  have hch : Across D a z [x, y] := List.isChain_cons_cons.mpr
    ⟨ha, List.isChain_cons_cons.mpr ⟨hxy, List.isChain_pair.mpr he⟩⟩
  obtain ⟨hc, hs⟩ := cut_replace h hp hd hch
  have hsub : (b ++ [x, y]).toFinset ⊆ S := by
    rw [hs]
    refine union_subset ((erase_subset _ _).trans hC) ?_
    intro u hu
    simp at hu
    rcases hu with rfl | rfl
    · exact (mem_sdiff.mp hx).1
    · exact (mem_sdiff.mp hy).1
  have hv : v ∈ C := by rw [← h.support]; simp
  have hpos := card_pos.mpr ⟨v, hv⟩
  have hlen := congrArg Finset.card hs
  rw [List.card_toFinset, List.dedup_eq_self.mpr hc.1, card_union_of_disjoint
    (hd.mono_left (erase_subset _ _)), card_erase_of_mem hv, List.card_toFinset,
    List.dedup_eq_self.mpr hp] at hlen
  simp only [List.length_cons, List.length_nil] at hlen
  have := hm _ hc hsub (by omega)
  omega

end

lemma light_reverse {S C : Finset V} {x a : V} (hD : Good D S) (hC : C ⊆ S)
    (hmax : Blocked D S C) (hsize : C.card + 2 ≤ S.card) (hx : x ∈ S \ C)
    (h : CircuitOn D C) (hl : degOn D S x < S.card) (ha : a ∈ C) (he : D.Adj x a) :
    ∀ v ∈ C, D.Adj x v := by
  obtain ⟨c, hc, hr⟩ := h
  intro v hv
  obtain ⟨r, hrc, hec⟩ := from_vertex hc hr hv
  rw [← hec] at ha
  rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with e | hvr
  · exact e ▸ he
  obtain ⟨l, t, rfl⟩ := List.append_of_mem hvr
  have hsplit : v :: (l ++ a :: t) = (v :: l ++ [a]) ++ t := by simp
  rw [hsplit] at hrc hec
  let b := v :: l ++ [a]
  have hbs : b.toFinset ⊆ C := by
    rw [← hec]
    exact fun _ hw => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hw))
  have hb : x ∉ b.reverse := fun e => (mem_sdiff.mp hx).2
    (hbs (List.mem_toFinset.mpr (List.mem_reverse.mp e)))
  have hno : ∀ u w, Slot b.reverse u w → (Back D).Adj u x → ¬ (Back D).Adj x w := by
    intro u w huv hxu hwx
    obtain ⟨s, p, ep⟩ := huv
    have hs : Slot (b ++ t) w u := by
      have el : b = p.reverse ++ w :: u :: s.reverse := by
        rw [← List.reverse_reverse b, ep]
        simp
      exact ⟨p.reverse, s.reverse ++ t, by rw [el, List.append_assoc]; rfl⟩
    exact no_insert hD hC hmax hsize hx w u (hec ▸ slot_edge hrc hs) hwx hxu
  have hadj : ∀ u ∈ b.reverse, ∀ w ∈ b.reverse, (Back D).Adj u x →
      (Back D).Adj u w → w ≠ x → (Back D).Adj w x ∨ (Back D).Adj x w :=
    fun u hu w hw hux huw hne => light_adj (D := D) hD (mem_sdiff.mp hx).1
      (hC (hbs (List.mem_toFinset.mpr (List.mem_reverse.mp hw))))
      (hC (hbs (List.mem_toFinset.mpr (List.mem_reverse.mp hu))))
      hne.symm hl (.inr ⟨hux, huw⟩)
  have hch : b.reverse.IsChain (Back D).Adj := List.isChain_reverse.mpr hrc.2.1.left_of_append
  exact propagate hch hb hadj hno (by
    rw [List.head?_reverse, List.getLast?_append_cons]
    simpa [Back] using he) v (by rw [List.getLast?_reverse]; rfl)

section
omit [DecidableRel D.Adj]

lemma on_first {S : Finset V} {x z : V} (h : On D S x z) (hne : x ≠ z) :
    ∃ y ∈ S, D.Adj x y := by
  obtain ⟨p, hh, ht, _, hc, hs⟩ := h
  cases p with
  | nil => simp at hh
  | cons u p =>
    simp at hh
    subst u
    cases p with
    | nil => simp at ht; exact (hne ht).elim
    | cons y p =>
      exact ⟨y, hs (by simp), (List.isChain_cons_cons.mp hc).1⟩

lemma on_last {S : Finset V} {x z : V} (h : On D S x z) (hne : x ≠ z) :
    ∃ y ∈ S, D.Adj y z := on_first (back_on h) hne.symm

lemma cut_as_first {C : Finset V} {a : V} (h : CircuitOn D C) (h0 : ∀ v, ¬ D.Adj v v)
    (ha : a ∈ C) : ∃ v z b, Cut D C v a z b := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨r, hr, hs⟩ := from_vertex hc he ha
  cases r with
  | nil => exact (h0 a ((circuit_iff.mp hr).2.2.2 a (by simp) a (by simp))).elim
  | cons v r =>
    have hne : r ++ [a] ≠ [] := by simp
    refine ⟨v, _, r ++ [a], circuit_turn (l := [a]) hr, ?_, List.head?_eq_some_head hne, by simp⟩
    rw [← List.cons_append, List.toFinset_append, union_comm, ← List.toFinset_append]
    exact hs

lemma cut_as_last {C : Finset V} {z : V} (h : CircuitOn D C) (h0 : ∀ v, ¬ D.Adj v v)
    (hz : z ∈ C) : ∃ v a b, Cut D C v a z b := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨r, hr, hs⟩ := from_vertex hc he hz
  have hne : r ≠ [] := by
    rintro rfl
    exact h0 z ((circuit_iff.mp hr).2.2.2 z (by simp) z (by simp))
  have ht := List.getLast?_eq_getLast_of_ne_nil hne
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp ht
  rw [hl] at hr hs
  refine ⟨_, _, z :: l, circuit_turn (l := z :: l) (r := [_]) hr, ?_, rfl,
    List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
  rw [show r.getLast hne :: z :: l = [r.getLast hne] ++ z :: l by rfl, List.toFinset_append, union_comm, ← List.toFinset_append]
  exact hs

end

lemma last_exit {S C : Finset V} {x y : V}
    (hD : Good D S) (hC : C ⊆ S) (hc : CircuitOn D C)
    (hx : x ∈ S \ C) (_hy : y ∈ S \ C) (hs : S \ C = {x, y})
    (h : ∀ v ∈ C, ¬ D.Adj x v) : ∃ z ∈ C, D.Adj x y ∧ D.Adj y z := by
  obtain ⟨c, hc, he⟩ := hc
  obtain ⟨z, _, hz, _, _⟩ := hc.2.2
  have hz' : z ∈ C := he ▸ List.mem_toFinset.mpr (List.mem_of_head? hz)
  obtain ⟨w, hw, u, hu, hp, hwu⟩ := path_cut_back
    (hD.strong x (mem_sdiff.mp hx).1 z (hC hz')) (mem_sdiff.mp hx).2 hz'
  have hne : x ≠ w := by rintro rfl; exact h u hu hwu
  have hwy : w = y := by
    rw [hs] at hw
    exact mem_singleton.mp ((mem_insert.mp hw).resolve_left hne.symm)
  subst w
  obtain ⟨v, hv, he'⟩ := on_first hp hne
  rw [hs] at hv
  rcases mem_insert.mp hv with rfl | hv
  · exact (hD.loopless _ he').elim
  · exact ⟨u, hu, mem_singleton.mp hv ▸ he', hwu⟩

lemma first_entry {S C : Finset V} {x y : V}
    (hD : Good D S) (hC : C ⊆ S) (hc : CircuitOn D C)
    (hx : x ∈ S \ C) (_hy : y ∈ S \ C) (hs : S \ C = {x, y})
    (h : ∀ v ∈ C, ¬ D.Adj v x) : ∃ a ∈ C, D.Adj a y ∧ D.Adj y x := by
  obtain ⟨c, hc, he⟩ := hc
  obtain ⟨a, _, ha, _, _⟩ := hc.2.2
  have ha' : a ∈ C := he ▸ List.mem_toFinset.mpr (List.mem_of_head? ha)
  obtain ⟨u, hu, w, hw, huw, hp⟩ := path_cut
    (hD.strong a (hC ha') x (mem_sdiff.mp hx).1) ha' (mem_sdiff.mp hx).2
  have hne : w ≠ x := by rintro rfl; exact h u hu huw
  have hwy : w = y := by
    rw [hs] at hw
    exact mem_singleton.mp ((mem_insert.mp hw).resolve_left hne)
  subst w
  obtain ⟨v, hv, he'⟩ := on_last hp hne
  rw [hs] at hv
  rcases mem_insert.mp hv with rfl | hv
  · exact (hD.loopless _ he').elim
  · exact ⟨u, hu, huw, mem_singleton.mp hv ▸ he'⟩

lemma two_heavy {S C : Finset V} {x y : V}
    (hD : Good D S) (hC : C ⊆ S) (hm : Blocked D S C) (hc : CircuitOn D C)
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (he : x ≠ y) (hs : S \ C = {x, y}) :
    S.card ≤ degOn D S x := by
  have hn : C.card + 2 ≤ S.card := by
    have hcard := congrArg Finset.card hs
    rw [card_sdiff_of_subset hC] at hcard
    simp [he] at hcard
    omega
  by_contra hlight
  have hl := lt_of_not_ge hlight
  by_cases hin : ∃ a ∈ C, D.Adj a x
  · obtain ⟨a, ha, hax⟩ := hin
    have hall := light_propagate hD hC hm hn hx hc hl ha hax
    have hno : ∀ z ∈ C, ¬ D.Adj x z := by
      intro z hz
      obtain ⟨v, u, b, cut⟩ := cut_as_last hc hD.loopless hz
      have hv : v ∈ C := by rw [← cut.support]; simp
      exact no_insert hD hC hm hn hx v z (cut_edges cut).2 (hall v hv)
    obtain ⟨z, hz, hxy, hyz⟩ := last_exit hD hC hc hx hy hs hno
    obtain ⟨v, u, b, cut⟩ := cut_as_last hc hD.loopless hz
    have hu : u ∈ C := by
      rw [← cut.support]
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_of_getLast? cut.finish))
    exact forbid_two cut hC hm hn hx hy he (hall u hu) hxy hyz
  simp only [not_exists, not_and] at hin
  obtain ⟨a, ha, hay, hyx⟩ := first_entry hD hC hc hx hy hs hin
  by_cases hout : ∃ z ∈ C, D.Adj x z
  · obtain ⟨z, hz, hxz⟩ := hout
    have hall := light_reverse hD hC hm hn hx hc hl hz hxz
    obtain ⟨v, u, b, cut⟩ := cut_as_first hc hD.loopless ha
    have hu : u ∈ C := by
      rw [← cut.support]
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_of_head? cut.start))
    exact forbid_two cut hC hm hn hy hx he.symm hay hyx (hall u hu)
  simp only [not_exists, not_and] at hout
  obtain ⟨_, _, hxy, _⟩ := last_exit hD hC hc hx hy hs hout
  have hne : x ≠ a := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ ha)
  exact hl.not_ge (hD.heavy x (mem_sdiff.mp hx).1
    ⟨a, hC ha, hne, hout a ha, hin a ha, y, (mem_sdiff.mp hy).1, .inr ⟨hxy, hay⟩⟩)

lemma two_tight {S C : Finset V} {x y : V}
    (hD : Good D S) (hC : C ⊆ S) (hm : Blocked D S C) (hc : CircuitOn D C)
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (he : x ≠ y) (hs : S \ C = {x, y}) :
    D.Adj x y ∧ D.Adj y x ∧
    ∀ u v, EdgeOn D C u v → (D.Adj u x ↔ ¬ D.Adj x v) := by
  have hn : C.card + 2 ≤ S.card := by
    have hcard := congrArg Finset.card hs
    rw [card_sdiff_of_subset hC] at hcard
    simp [he] at hcard
    omega
  have hno := no_insert hD hC hm hn hx
  have hb := cycle_bound hc hD.loopless hno
  have hh := two_heavy hD hC hm hc hx hy he hs
  rw [show S = C ∪ S \ C from (union_sdiff_of_subset hC).symm,
    split_degree disjoint_sdiff, hs] at hh
  rw [card_union_of_disjoint (show Disjoint C ({x, y} : Finset V) by rw [← hs]; exact disjoint_sdiff)] at hh
  simp only [card_insert_of_notMem (show x ∉ ({y} : Finset V) by simpa using he), card_singleton] at hh
  have hd : degOn D {x, y} x = (if D.Adj x y then 1 else 0) +
      (if D.Adj y x then 1 else 0) := by
    unfold degOn
    rw [filter_insert, filter_insert, if_neg (hD.loopless x), if_neg (hD.loopless x)]
    by_cases hxy : D.Adj x y <;> by_cases hyx : D.Adj y x <;> simp [filter_singleton, hxy, hyx]
  rw [hd] at hh
  by_cases hxy : D.Adj x y
  · by_cases hyx : D.Adj y x
    · rw [if_pos hxy, if_pos hyx] at hh
      exact ⟨hxy, hyx, cycle_tight hc hno (by omega)⟩
    · rw [if_pos hxy, if_neg hyx] at hh
      omega
  · rw [if_neg hxy] at hh
    split at hh <;> omega

def PairOutside (D : Digraph V) [DecidableRel D.Adj] (S C : Finset V) (x y : V) : Prop :=
  Good D S ∧ C ⊆ S ∧ Blocked D S C ∧ CircuitOn D C ∧ x ∈ S \ C ∧ y ∈ S \ C ∧
    x ≠ y ∧ S \ C = {x, y}

lemma pair_swap {S C : Finset V} {x y : V} (h : PairOutside D S C x y) :
    PairOutside D S C y x := by
  obtain ⟨hD, hC, hm, hc, hx, hy, he, hs⟩ := h
  exact ⟨hD, hC, hm, hc, hy, hx, he.symm, hs.trans (pair_comm _ _)⟩

lemma pair_tight {S C : Finset V} {x y : V} (h : PairOutside D S C x y) :
    D.Adj x y ∧ D.Adj y x ∧
    ∀ u v, EdgeOn D C u v → (D.Adj u x ↔ ¬ D.Adj x v) := by
  obtain ⟨hD, hC, hm, hc, hx, hy, he, hs⟩ := h
  exact two_tight hD hC hm hc hx hy he hs

omit [DecidableRel D.Adj] in
lemma cut_edge {C : Finset V} {u v : V} (h : EdgeOn D C u v) :
    ∃ z b, Cut D C v u z b := by
  obtain ⟨r, hc, he⟩ := h
  have hn : r ++ [u] ≠ [] := by simp
  refine ⟨_, r ++ [u], circuit_turn (l := [u]) hc, ?_, List.head?_eq_some_head hn, ?_⟩
  · rw [← List.cons_append, List.toFinset_append, union_comm, ← List.toFinset_append]
    exact he
  · rw [List.getLast?_append_cons]
    rfl

lemma push_other {S C : Finset V} {x y u v : V}
    (h : PairOutside D S C x y) (he : EdgeOn D C u v) (hu : D.Adj u x) : D.Adj v y := by
  have ht := pair_tight h
  have ht' := pair_tight (pair_swap h)
  obtain ⟨hD, hC, hm, hc, hx, hy, hne, hs⟩ := h
  have hn : C.card + 2 ≤ S.card := by
    have hcard := congrArg Finset.card hs
    rw [card_sdiff_of_subset hC] at hcard
    simp [hne] at hcard
    omega
  obtain ⟨z, b, hcut⟩ := cut_edge he
  exact (ht'.2.2 v z (cut_edges hcut).2).mpr (forbid_two hcut hC hm hn hx hy hne hu ht.1)

lemma exchange {S C : Finset V} {x y u v : V}
    (h : PairOutside D S C x y) (he : EdgeOn D C u v) (hu : D.Adj u x)
    (hv : ¬ D.Adj v x) : PairOutside D S (insert x (C.erase v)) v y := by
  have ht := pair_tight h
  obtain ⟨hD, hC, hm, hc, hx, hy, hne, hs⟩ := h
  obtain ⟨z, b, hcut⟩ := cut_edge he
  have hvC : v ∈ C := by rw [← hcut.support]; simp
  have hvx : v ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ hvC)
  have hvy : v ≠ y := fun e => (mem_sdiff.mp hy).2 (e ▸ hvC)
  have hxz : D.Adj x z := by
    by_contra hn
    exact hv ((ht.2.2 v z (cut_edges hcut).2).mpr hn)
  have ha : Across D u z [x] := List.isChain_cons_cons.mpr ⟨hu, List.isChain_pair.mpr hxz⟩
  have hd : Disjoint C [x].toFinset := by simpa using (mem_sdiff.mp hx).2
  obtain ⟨hq, hqe⟩ := cut_replace hcut (by simp) hd ha
  let B := insert x (C.erase v)
  have hbe : (b ++ [x]).toFinset = B := by rw [hqe]; ext w; simp [B]
  have hb : B ⊆ S := insert_subset (mem_sdiff.mp hx).1 ((erase_subset _ _).trans hC)
  have hcard : B.card = C.card := by
    rw [show B = insert x (C.erase v) from rfl, card_insert_of_notMem
      (fun e => (mem_sdiff.mp hx).2 (mem_erase.mp e).2), card_erase_of_mem hvC]
    have hpos := card_pos.mpr ⟨v, hvC⟩
    omega
  have hmax : Blocked D S B := by
    intro p hp hps hn
    rw [hcard] at hn
    exact hm p hp hps hn
  have hdiff : S \ B = {v, y} := by
    ext w
    have hw : (w ∈ S ∧ w ∉ C) ↔ w = x ∨ w = y := by
      rw [← mem_sdiff, hs]
      simp
    have hvS := hC hvC
    have hyS := (mem_sdiff.mp hy).1
    have hyC := (mem_sdiff.mp hy).2
    have hxC := (mem_sdiff.mp hx).2
    simp only [B, mem_sdiff, mem_insert, mem_erase, mem_singleton]
    grind
  exact ⟨hD, hb, hmax, ⟨_, hq, hbe⟩, by rw [hdiff]; simp, by rw [hdiff]; simp, hvy, hdiff⟩

lemma isolated_change {S C : Finset V} {x y u v : V}
    (h : PairOutside D S C x y) (he : EdgeOn D C u v) (hu : D.Adj u x)
    (hv : ¬ D.Adj v x) : ¬ D.Adj u y :=
  fun hy => ((pair_tight (pair_swap h)).2.2 u v he).mp hy
    (pair_tight (exchange h he hu hv)).2.1

section
omit [DecidableRel D.Adj]

lemma walk_edges {C : Finset V} {c : List V} {P : V → Prop}
    (hc : Circuit D c) (he : c.toFinset = C)
    (h : ∀ u v, EdgeOn D C u v → P u → P v)
    (hstart : ∀ u ∈ c.head?, P u) : ∀ v ∈ c, P v := by
  have hstep : ∀ u v, Slot c u v → P u → P v :=
    fun u v hu => h u v (he ▸ slot_edge hc hu)
  clear hc he h
  induction c with
  | nil => simp
  | cons u c ih =>
    have hu := hstart u (by simp)
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hu
    · exact ih (fun w hw => hstep u w (slot_cons.mpr (.inl ⟨rfl, hw⟩)) hu)
        (fun a b hab => hstep a b (slot_cons.mpr (.inr hab))) v hv

lemma spread {C : Finset V} {P : V → Prop} (hc : CircuitOn D C)
    (h : ∀ u v, EdgeOn D C u v → P u → P v)
    (hstart : ∃ u ∈ C, P u) : ∀ v ∈ C, P v := by
  obtain ⟨c, hc, he⟩ := hc
  obtain ⟨u, hu, hpu⟩ := hstart
  obtain ⟨r, hr, he'⟩ := from_vertex hc he hu
  intro v hv
  rw [← he'] at hv
  exact walk_edges hr he' h (by simpa using hpu) v (List.mem_toFinset.mp hv)

lemma triple_cut {C : Finset V} {c l r : List V} {u v w : V}
    (hc : Circuit D c) (h : c.toFinset = C) (he : c = l ++ u :: v :: w :: r) :
    ∃ b, Cut D C v u w b := by
  subst c
  rw [show l ++ u :: v :: w :: r = (l ++ [u]) ++ v :: w :: r by simp] at hc h
  refine ⟨w :: r ++ (l ++ [u]), circuit_turn hc, ?_, rfl, ?_⟩
  · rw [← List.cons_append, List.toFinset_append, union_comm, ← List.toFinset_append]
    exact h
  · rw [← List.append_assoc, List.getLast?_append_cons]
    rfl

omit [DecidableEq V] in
lemma pair_walk {r : List V} {u v : V} {P : V → Prop}
    (h : ∀ a b w l t, u :: v :: r = l ++ a :: b :: w :: t → P a → P b → P w)
    (hu : P u) (hv : P v) : ∀ z ∈ u :: v :: r, P z := by
  induction r generalizing u v with
  | nil => simp [hu, hv]
  | cons w r ih =>
    have hw := h u v w [] r rfl hu hv
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hu
    · exact ih (fun a b w' l t e => h a b w' (u :: l) t (by rw [List.cons_append, e]))
        hv hw z hz

end

lemma run_step {S C : Finset V} {x y u v w : V} {b : List V}
    (h : PairOutside D S C x y) (he : Cut D C v u w b) (hu : D.Adj u x)
    (hv : D.Adj v x) : D.Adj w x := by
  by_contra hn
  exact isolated_change h (cut_edges he).2 hv hn (push_other h (cut_edges he).1 hu)

lemma no_run {S C : Finset V} {x y u v : V}
    (h : PairOutside D S C x y) (he : EdgeOn D C u v) (hu : D.Adj u x) : ¬ D.Adj v x := by
  intro hv
  have ht := pair_tight h
  have ht' := pair_tight (pair_swap h)
  have hdata := h
  obtain ⟨hD, hC, _, hc', hx, hy, _, hs⟩ := hdata
  obtain ⟨r, hc, hec⟩ := he
  have hall : ∀ z ∈ C, D.Adj z x := by
    intro z hz
    rw [← hec] at hz
    refine pair_walk (r := r) (P := fun a => D.Adj a x) ?_ hu hv z (List.mem_toFinset.mp hz)
    intro a b w l t he' ha hb
    obtain ⟨p, cut⟩ := triple_cut hc hec he'
    exact run_step h cut ha hb
  have hno : ∀ z ∈ C, ¬ D.Adj x z := by
    intro z hz
    obtain ⟨v, a, b, cut⟩ := cut_as_last hc' hD.loopless hz
    have hvC : v ∈ C := by rw [← cut.support]; simp
    exact (ht.2.2 v z (cut_edges cut).2).mp (hall v hvC)
  obtain ⟨z, hz, _, hyz⟩ := last_exit hD hC hc' hx hy hs hno
  obtain ⟨v', a, b, cut⟩ := cut_as_last hc' hD.loopless hz
  have ha : a ∈ C := by
    rw [← cut.support]
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_of_getLast? cut.finish))
  exact (ht'.2.2 v' z (cut_edges cut).2).mp (push_other h (cut_edges cut).1 (hall a ha)) hyz

lemma alternating {S C : Finset V} {x y u : V}
    (h : PairOutside D S C x y) (hu : u ∈ C) :
    (D.Adj u x ∧ D.Adj x u ∧ ¬ D.Adj u y ∧ ¬ D.Adj y u) ∨
    (D.Adj u y ∧ D.Adj y u ∧ ¬ D.Adj u x ∧ ¬ D.Adj x u) := by
  have hdata := h
  obtain ⟨hd, hC, _, hc, hx, _, _, hs⟩ := hdata
  have pair : ∀ v ∈ C, D.Adj v x ∨ D.Adj v y := by
    have hp := hd.strong u (hC hu) x (mem_sdiff.mp hx).1
    obtain ⟨a, ha, z, hz, haz, _⟩ := path_cut hp hu (mem_sdiff.mp hx).2
    rw [hs] at hz
    refine spread (P := fun w => D.Adj w x ∨ D.Adj w y) hc ?_ ⟨a, ha, ?_⟩
    · intro v w he hp
      exact hp.elim (fun h' => .inr (push_other h he h'))
        (fun h' => .inl (push_other (pair_swap h) he h'))
    · rcases mem_insert.mp hz with rfl | hz
      · exact .inl haz
      · exact .inr (mem_singleton.mp hz ▸ haz)
  obtain ⟨v, a, b, cut⟩ := cut_as_last hc hd.loopless hu
  have hv : v ∈ C := by rw [← cut.support]; simp
  have he := (cut_edges cut).2
  rcases pair v hv with hvx | hvy
  · have hy := push_other h he hvx
    have hnx := no_run h he hvx
    have hvy := isolated_change h he hvx hnx
    exact .inr ⟨hy, Classical.byContradiction fun e => hvy (((pair_tight (pair_swap h)).2.2 v u he).mpr e),
      hnx, ((pair_tight h).2.2 v u he).mp hvx⟩
  · have hx' := push_other (pair_swap h) he hvy
    have hny := no_run (pair_swap h) he hvy
    have hvx := isolated_change (pair_swap h) he hvy hny
    exact .inl ⟨hx', by_contra fun e => hvx (((pair_tight h).2.2 v u he).mpr e),
      hny, ((pair_tight (pair_swap h)).2.2 v u he).mp hvy⟩

def Balanced (D : Digraph V) (S : Finset V) : Prop :=
  4 ≤ S.card ∧ ∃ A : Finset V, A ⊆ S ∧ 2 * A.card = S.card ∧
    ∀ x ∈ S, ∀ y ∈ S, D.Adj x y ↔ (x ∈ A ↔ y ∉ A)
lemma pair_class {S C : Finset V} {x y v : V} (h : PairOutside D S C x y) (hv : v ∈ S) :
    (D.Adj x v ↔ D.Adj v x) ∧ (D.Adj x v ↔ ¬ D.Adj y v) := by
  have ht := pair_tight h
  have hd := h.1
  have hdata := h
  obtain ⟨_, _, _, _, _, _, _, hs⟩ := hdata
  by_cases hmem : v ∈ C
  · rcases alternating h hmem with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · exact ⟨iff_of_true h₂ h₁, iff_of_true h₂ h₄⟩
    · exact ⟨iff_of_false h₄ h₃, iff_of_false h₄ (not_not.mpr h₂)⟩
  have he : v ∈ S \ C := mem_sdiff.mpr ⟨hv, hmem⟩
  rw [hs] at he
  rcases mem_insert.mp he with rfl | he
  · exact ⟨Iff.rfl, iff_of_false (hd.loopless _) (not_not.mpr ht.2.1)⟩
  · obtain rfl := mem_singleton.mp he
    exact ⟨iff_of_true ht.1 ht.2.1, iff_of_true ht.1 (hd.loopless _)⟩

lemma exchange_at {S C : Finset V} {x y v : V}
    (h : PairOutside D S C x y) (hv : v ∈ S) (hne : v ≠ x) (hvx : ¬ D.Adj v x) :
    PairOutside D S (insert x (C.erase v)) v y := by
  have hdata := h
  obtain ⟨hd, _, _, hc, _, _, _, hs⟩ := hdata
  have hvC : v ∈ C := by
    by_contra he
    have hmem := mem_sdiff.mpr ⟨hv, he⟩
    rw [hs] at hmem
    have hvy := mem_singleton.mp ((mem_insert.mp hmem).resolve_left hne)
    exact hvx (hvy ▸ (pair_tight h).2.1)
  obtain ⟨a, z, b, cut⟩ := cut_at hc hd.loopless hvC
  have ha : D.Adj a x := (pair_tight h).2.2 a v (cut_edges cut).1 |>.mpr
    (fun he => hvx ((pair_class h hv).1.mp he))
  exact exchange h (cut_edges cut).1 ha hvx

lemma profile {S C : Finset V} {x y v : V} (h : PairOutside D S C x y) (hv : v ∈ S)
    (hvx : ¬ D.Adj v x) : ∀ w ∈ S, D.Adj v w ↔ D.Adj x w := by
  by_cases hne : v = x
  · subst v; exact fun _ _ => Iff.rfl
  have h' := exchange_at h hv hne hvx
  exact fun w hw => (pair_class h' hw).2.trans (pair_class h hw).2.symm

lemma part_degree {S C : Finset V} {x y : V} (h : PairOutside D S C x y) :
    S.card ≤ 2 * (S.filter (D.Adj x)).card := by
  have hdata := h
  obtain ⟨hd, hC, hm, hc, hx, hy, he, hs⟩ := hdata
  have hh := two_heavy hd hC hm hc hx hy he hs
  have hsub : S.filter (fun u => D.Adj u x) = S.filter (D.Adj x) := by
    ext u
    simp only [mem_filter]
    exact and_congr_right (fun hu => (pair_class h hu).1.symm)
  rw [degOn, hsub] at hh
  omega

lemma two_balanced {S C : Finset V} {x y : V}
    (h : PairOutside D S C x y) (hn : 4 ≤ S.card) : Balanced D S := by
  have hd := part_degree h
  have hd' := part_degree (pair_swap h)
  have he : S.filter (D.Adj y) = S.filter (fun u => ¬ D.Adj x u) := by
    ext u
    simp only [mem_filter]
    exact and_congr_right (fun hu => (pair_class (pair_swap h) hu).2)
  rw [he] at hd'
  have hcard := card_filter_add_card_filter_not (s := S) (D.Adj x)
  refine ⟨hn, S.filter (D.Adj x), filter_subset _ _, by omega, ?_⟩
  intro u hu v hv
  simp only [mem_filter, hu, hv, true_and]
  by_cases hux : D.Adj x u
  · have huy : ¬ D.Adj u y := by
      intro he'
      exact (pair_class h hu).2.mp hux ((pair_class (pair_swap h) hu).1.mpr he')
    rw [profile (pair_swap h) hu huy v hv, (pair_class (pair_swap h) hv).2]
    simp [hux]
  · rw [profile h hu (fun he' => hux ((pair_class h hu).1.mpr he')) v hv]
    simp [hux]

lemma cut_from_empty {C : Finset V} {b : List V} {a z : V}
    (h : Gap D C b [] a z) : ∃ w r, Cut D C a w z r := by
  have hc := gap_circuit h
  have hs := h.support
  have hh := h.start
  obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.mp h.finish
  rw [List.append_nil] at hc hs
  have hn : r ≠ [] := by
    intro he
    rw [he] at hh
    exact h.diff (by simpa using hh)
  have hr : r.head? = some z := by rw [List.head?_append_of_ne_nil _ hn] at hh; exact hh
  refine ⟨_, r, circuit_turn (l := r) (r := [a]) hc, ?_, hr, List.getLast?_eq_getLast_of_ne_nil hn⟩
  rw [show a :: r = [a] ++ r by rfl, List.toFinset_append, union_comm, ← List.toFinset_append]
  exact hs

lemma missing_predecessor {S C : Finset V} {a z x : V} {b p : List V}
    (h : Cut D C a x z b) (hC : C ⊆ S) (hm : Blocked D S C)
    (hn : C.card + 2 ≤ S.card) (hp : p.Nodup) (hs : p.toFinset = S \ C)
    (ha : Across D x z p) : False := by
  have hd : Disjoint C p.toFinset := by rw [hs]; exact disjoint_sdiff
  obtain ⟨hq, he⟩ := cut_replace h hp hd ha
  have hsub : (b ++ p).toFinset ⊆ S := by
    rw [he, hs]
    exact union_subset ((erase_subset _ _).trans hC) sdiff_subset
  have hmem : a ∈ C := by rw [← h.support]; simp
  have hcard := congrArg Finset.card he
  rw [List.card_toFinset, List.dedup_eq_self.mpr hq.1, card_union_of_disjoint
    (hd.mono_left (erase_subset _ _)), card_erase_of_mem hmem, hs, card_sdiff_of_subset hC] at hcard
  have hpos := card_pos.mpr ⟨a, hmem⟩
  have := hm _ hq hsub (by omega)
  omega

lemma tight_cut {S C : Finset V} {x a : V}
    (hD : Good D S) (hC : C ⊆ S) (hm : Blocked D S C)
    (hc : CircuitOn D C) (hn : C.card + 2 ≤ S.card)
    (hx : x ∈ S \ C) (ha : a ∈ C) (hax : D.Adj a x)
    (hmissing : ∃ w ∈ C, ¬ D.Adj w x) (ht : C.card ≤ degOn D C x) :
    ∃ v u z b, Cut D C v u z b ∧ D.Adj u x ∧ D.Adj x z ∧ ¬ D.Adj v x ∧ ¬ D.Adj x v := by
  have htight := cycle_tight hc (no_insert hD hC hm hn hx) ht
  have he : ∃ u v, EdgeOn D C u v ∧ D.Adj u x ∧ ¬ D.Adj v x := by
    by_contra hno
    obtain ⟨w, hw, hnx⟩ := hmissing
    exact hnx (spread (P := fun y => D.Adj y x) hc
      (fun u v he hu => Classical.byContradiction fun hv => hno ⟨u, v, he, hu, hv⟩)
      ⟨a, ha, hax⟩ w hw)
  obtain ⟨u, v, he, hu, hv⟩ := he
  obtain ⟨z, b, cut⟩ := cut_edge he
  exact ⟨v, u, z, b, cut, hu, Classical.byContradiction
    (fun he' => hv ((htight v z (cut_edges cut).2).mpr he')), hv, (htight u v he).mp hu⟩

lemma singleton_bound {S C : Finset V} {x v u z : V} {b : List V}
    (hD : Good D S) (hC : C ⊆ S) (hm : Blocked D S C)
    (hn : C.card + 2 ≤ S.card) (hx : x ∈ S \ C) (h : Cut D C v u z b)
    (hux : D.Adj u x) (hxz : D.Adj x z) (hnv : ¬ D.Adj v x) (hxn : ¬ D.Adj x v) :
    degOn D C v ≤ C.card := by
  have hv : v ∈ C := by rw [← h.support]; simp
  have hvx : v ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ hv)
  have hd : Disjoint C [x].toFinset := by simpa using (mem_sdiff.mp hx).2
  have ha : Across D u z [x] := List.isChain_cons_cons.mpr ⟨hux, List.isChain_pair.mpr hxz⟩
  obtain ⟨hq, he⟩ := cut_replace h (by simp) hd ha
  let B := insert x (C.erase v)
  have hbe : (b ++ [x]).toFinset = B := by rw [he]; ext w; simp [B]
  have hs : B ⊆ S := insert_subset (mem_sdiff.mp hx).1 ((erase_subset _ _).trans hC)
  have hcard : B.card = C.card := by
    rw [show B = insert x (C.erase v) from rfl, card_insert_of_notMem
      (fun e => (mem_sdiff.mp hx).2 (mem_erase.mp e).2), card_erase_of_mem hv]
    have hpos := card_pos.mpr ⟨v, hv⟩
    omega
  have hm' : Blocked D S B := by
    intro p hp hps hlen
    rw [hcard] at hlen
    exact hm p hp hps hlen
  have hvB : v ∈ S \ B := mem_sdiff.mpr ⟨hC hv, by simp [B, hvx]⟩
  have hno := no_insert hD hs hm' (by omega) hvB
  have hdeg := cycle_bound ⟨_, hq, hbe⟩ hD.loopless hno
  rw [hcard, degree_omit (show x ∈ B by simp [B]) hnv hxn] at hdeg
  have hbr : B.erase x = C.erase v := by
    exact erase_insert (fun e => (mem_sdiff.mp hx).2 (mem_erase.mp e).2)
  rw [hbr] at hdeg
  rwa [degree_omit hv (hD.loopless v) (hD.loopless v)]

lemma forbid_path {S C : Finset V} {u v x y : V}
    (h : EdgeOn D C u v) (hC : C ⊆ S) (hm : Blocked D S C) (hn : C.card + 3 ≤ S.card)
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hne : x ≠ y)
    (ha : D.Adj u x) (hxy : D.Adj x y) : ¬ D.Adj y v := by
  intro he
  obtain ⟨r, hc, hs⟩ := h
  have hslot : Slot (u :: v :: r) u v := ⟨[], r, rfl⟩
  obtain ⟨q, hq, hh, ht, _, hch⟩ := keep_slot (D := D) (p := [x, y]) hslot
  have hp : [x, y].Nodup := by simp [hne]
  have hd : (u :: v :: r).Disjoint [x, y] := by
    intro w hw hw'
    have hwC := hs ▸ List.mem_toFinset.mpr hw
    simp at hw'
    rcases hw' with rfl | rfl
    · exact (mem_sdiff.mp hx).2 hwC
    · exact (mem_sdiff.mp hy).2 hwC
  have hnd := hq.nodup_iff.mpr (hc.1.append hp hd)
  have hqc : Circuit D q := by
    obtain ⟨_, _, _, hl⟩ := circuit_iff.mp hc
    refine circuit_iff.mpr ⟨?_, hnd, hch hc.2.1 (List.isChain_pair.mpr hxy)
      (by simpa using ha) (by simpa using he), ?_⟩
    · intro hnil
      rw [hnil] at hh
      simp at hh
    · rw [hh, ht]
      exact hl
  have hqe : q.toFinset = C ∪ [x, y].toFinset := by
    rw [List.toFinset_eq_of_perm _ _ hq, List.toFinset_append, hs]
  have hsub : q.toFinset ⊆ S := by
    rw [hqe]
    refine union_subset hC ?_
    intro w hw
    simp at hw
    rcases hw with rfl | rfl
    · exact (mem_sdiff.mp hx).1
    · exact (mem_sdiff.mp hy).1
  have hcard := hq.length_eq
  have hlen := congrArg Finset.card hs
  rw [List.card_toFinset, List.dedup_eq_self.mpr hc.1] at hlen
  simp only [List.length_append, List.length_cons, List.length_nil] at hcard hlen
  have := hm q hqc hsub (by omega)
  omega

lemma mixed_excluded {S C : Finset V} {x a : V}
    (hD : Good D S) (hC : C ⊆ S) (hm : Blocked D S C)
    (hc : CircuitOn D C) (hn : C.card + 3 ≤ S.card)
    (hx : x ∈ S \ C) (ha : a ∈ C) (hax : D.Adj a x)
    (hmissing : ∃ w ∈ C, ¬ D.Adj w x) (hb : degOn D (S \ C) x ≤ (S \ C).card) : False := by
  have hheavy : S.card ≤ degOn D S x := by
    by_contra hl
    obtain ⟨w, hw, hnx⟩ := hmissing
    exact hnx (light_propagate hD hC hm (by omega) hx hc (lt_of_not_ge hl) ha hax w hw)
  have he : S = C ∪ (S \ C) := (union_sdiff_of_subset hC).symm
  have hs := hheavy
  rw [he, split_degree disjoint_sdiff, card_union_of_disjoint disjoint_sdiff] at hs
  obtain ⟨v, u, z, b, cut, hux, hxz, hnv, hxn⟩ :=
    tight_cut hD hC hm hc (by omega) hx ha hax hmissing (by omega)
  have hv : v ∈ C := by rw [← cut.support]; simp
  have hu : u ∈ C := by
    rw [← cut.support]
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_of_getLast? cut.finish))
  have huv := (circuit_iff.mp cut.route).2.2.2 u
    (by rw [List.getLast?_cons_of_ne_nil (by
          have ht := cut.finish
          rintro rfl
          simp at ht), cut.finish]; simp) v (by simp)
  have hvx : v ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ hv)
  have hhv := hD.heavy v (hC hv)
    ⟨x, (mem_sdiff.mp hx).1, hvx, hnv, hxn, u, hC hu, .inl ⟨huv, hux⟩⟩
  have hsep : ∀ w ∈ S \ C, (¬ D.Adj x w ∨ ¬ D.Adj w v) ∧ (¬ D.Adj v w ∨ ¬ D.Adj w x) := by
    intro w hw
    by_cases heq : w = x
    · subst w; exact ⟨.inl (hD.loopless _), .inr (hD.loopless _)⟩
    constructor
    · by_cases h : D.Adj x w
      · exact .inr (forbid_path (cut_edges cut).1 hC hm hn hx hw (Ne.symm heq) hux h)
      · exact .inl h
    · by_cases h : D.Adj v w
      · exact .inr (fun hwx => forbid_path (cut_edges cut).2 hC hm hn hw hx heq h hwx hxz)
      · exact .inl h
  have hsum := degree_except hx hxn hnv (hD.loopless x) hsep
  have hvc := singleton_bound hD hC hm (by omega) hx cut hux hxz hnv hxn
  have hxc := cycle_bound hc hD.loopless (no_insert hD hC hm (by omega) hx)
  rw [he, split_degree disjoint_sdiff, card_union_of_disjoint disjoint_sdiff] at hhv
  have hpos := card_pos.mpr ⟨x, hx⟩
  omega

lemma no_large_gap {S : Finset V} {c : List V} (hD : Good D S)
    (hc : Circuit D c) (hs : c.toFinset ⊆ S) (hm : Blocked D S c.toFinset)
    (hn : c.toFinset.card + 3 ≤ S.card) : False := by
  have hcsize : c.toFinset.card = c.length := by
    rw [List.card_toFinset, List.dedup_eq_self.mpr hc.1]
  obtain ⟨b, g, a, z, h, hl, hmin⟩ := min_gap hD hc hs (by omega)
  have hnil := gap_empty hD hs h hmin hm hn hl
  subst g
  obtain ⟨w, r, cut⟩ := cut_from_empty h
  obtain ⟨x, hx, y, hy, hax, ⟨p, hh, ht, hp, hch, hps⟩, hyz⟩ := hl
  have hne : p ≠ [] := by rintro rfl; simp at hh
  have htail := hch.append (List.isChain_singleton z) (by simpa [ht] using hyz)
  have ha : Across D a z p := htail.cons (by simpa [List.head?_append_of_ne_nil _ hne, hh] using hax)
  have hall := covering hD hs h hmin hm (by omega) hp hne hps ha
  have hdeg := (spanning_degree hD hs h hmin hm hn hp hne hps ha hh).1
  have haC : a ∈ c.toFinset := by rw [← cut.support]; simp
  have hw : w ∈ c.toFinset := by
    rw [← cut.support]
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_of_getLast? cut.finish))
  have hmissing : ¬ D.Adj w x := by
    intro he
    exact missing_predecessor cut hs hm (by omega) hp hall
      (htail.cons (by simpa [List.head?_append_of_ne_nil _ hne, hh] using he))
  exact mixed_excluded hD hs hm ⟨c, hc, rfl⟩ hn hx haC hax ⟨w, hw, hmissing⟩ hdeg

def LocalOn (D : Digraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ¬ PairOn D S x

omit [DecidableRel D.Adj] in
lemma chord_shorter {S : Finset V} {u v : V}
    (hv : v ∈ S) (hne : u ≠ v) (he : D.Adj u v)
    (hno : ∀ q : List V, Circuit D q → q.toFinset ⊆ S → S.card ≤ q.length) :
    ∀ r, Circuit D (u :: r) → (u :: r).toFinset = S → r.head? = some v := by
  intro r hc hs
  rw [← hs] at hv
  have hm := (List.mem_cons.mp (List.mem_toFinset.mp hv)).resolve_left hne.symm
  obtain ⟨l, t, rfl⟩ := List.append_of_mem hm
  by_cases hl : l = []
  · subst l; rfl
  have hturn := circuit_turn (l := u :: l) (r := v :: t) hc
  have hch : Circuit D (v :: t ++ [u]) := by
    have h₂ : (v :: t).IsChain D.Adj := hturn.2.1.left_of_append
    have h₃ := ((List.isChain_append (l₁ := v :: t) (l₂ := u :: l)).mp hturn.2.1).2.2
    have hnd : (v :: t ++ [u]).Nodup := by
      have h' : (v :: t ++ [u] ++ l).Nodup := by simpa using hturn.1
      exact h'.of_append_left
    exact ⟨hnd, h₂.append (List.isChain_singleton u) (by simpa using h₃),
      v, u, rfl, by rw [List.getLast?_append_cons]; rfl, he⟩
  have hsub : (v :: t ++ [u]).toFinset ⊆ S := by
    rw [← hs]
    intro x hx
    simp at hx ⊢
    tauto
  have hsize := hno _ hch hsub
  have hlen := congrArg Finset.card hs
  rw [List.card_toFinset, List.dedup_eq_self.mpr hc.1] at hlen
  simp only [List.length_cons, List.length_append, List.length_nil] at hlen hsize
  have := List.length_pos_iff.mpr hl
  omega

omit [DecidableRel D.Adj] in
lemma chord_in {S : Finset V} {u v : V}
    (hu : u ∈ S) (hne : u ≠ v) (he : D.Adj u v)
    (hno : ∀ q : List V, Circuit D q → q.toFinset ⊆ S → S.card ≤ q.length) :
    ∀ r, Circuit D (v :: r) → (v :: r).toFinset = S → r.getLast? = some u := by
  intro r hc hs
  rw [← hs] at hu
  have hm := (List.mem_cons.mp (List.mem_toFinset.mp hu)).resolve_left hne
  obtain ⟨l, t, rfl⟩ := List.append_of_mem hm
  by_cases ht : t = []
  · subst t; rw [List.getLast?_append_cons]; rfl
  have h' : Circuit D (v :: l ++ [u]) := by
    have hh : Circuit D ((v :: l ++ [u]) ++ t) := by simpa using hc
    exact ⟨hh.1.of_append_left, hh.2.1.left_of_append, v, u, rfl,
      by rw [List.getLast?_append_cons]; rfl, he⟩
  have hsub : (v :: l ++ [u]).toFinset ⊆ S := by
    rw [← hs]
    intro x hx
    simp at hx ⊢
    tauto
  have hsize := hno _ h' hsub
  have hlen := congrArg Finset.card hs
  rw [List.card_toFinset, List.dedup_eq_self.mpr hc.1] at hlen
  simp only [List.length_cons, List.length_append, List.length_nil] at hlen hsize
  have := List.length_pos_iff.mpr ht
  omega

lemma only_cycle {S : Finset V} (hD : Good D S) (hn : 3 ≤ S.card)
    (hno : ∀ q : List V, Circuit D q → q.toFinset ⊆ S → S.card ≤ q.length) :
    LocalOn D S := by
  obtain ⟨c, hc, he⟩ := hamilton hD (by omega)
  intro x hx hp
  obtain ⟨y, hy, hne, _, _, z, hz, h⟩ := hp
  obtain ⟨r, hr, hs⟩ := from_vertex hc he hz
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hzx : z ≠ x := fun e => hD.loopless z (e ▸ h₁)
    have hzy : z ≠ y := fun e => hD.loopless z (e ▸ h₂)
    exact hne (Option.some.inj ((chord_shorter hx hzx h₁ hno r hr hs).symm.trans
      (chord_shorter hy hzy h₂ hno r hr hs)))
  · have hxz : x ≠ z := fun e => hD.loopless x (e ▸ h₁)
    have hyz : y ≠ z := fun e => hD.loopless y (e ▸ h₂)
    exact hne (Option.some.inj ((chord_in hx hxz h₁ hno r hr hs).symm.trans
      (chord_in hy hyz h₂ hno r hr hs)))

lemma near_hamilton {S : Finset V} (hD : Good D S) (hn : 4 ≤ S.card) :
    (∃ c : List V, Circuit D c ∧ c.toFinset ⊆ S ∧ c.length + 1 = S.card) ∨
    LocalOn D S ∨ Balanced D S := by
  by_cases he : ∃ c : List V, Circuit D c ∧ c.toFinset ⊆ S ∧ c.length < S.card
  · obtain ⟨c, hc, hs, hlt, hm⟩ := longest (fun c => c.length < S.card) he
    have hsize : c.toFinset.card = c.length := by
      rw [List.card_toFinset, List.dedup_eq_self.mpr hc.1]
    have hmax : Blocked D S c.toFinset := by
      intro q hq hqs hlen
      by_contra hn'
      exact (hm q hq hqs (lt_of_not_ge hn')).not_gt (by omega)
    by_cases h₁ : c.length + 1 = S.card
    · exact .inl ⟨c, hc, hs, h₁⟩
    have h₂ : c.length + 2 = S.card := by
      by_contra h₃
      exact no_large_gap hD hc hs hmax (by omega)
    obtain ⟨x, y, hne, hy⟩ := card_eq_two.mp
      (show (S \ c.toFinset).card = 2 by rw [card_sdiff_of_subset hs]; omega)
    exact .inr (.inr (two_balanced
      ⟨hD, hs, hmax, ⟨c, hc, rfl⟩, by rw [hy]; simp, by rw [hy]; simp, hne, hy⟩ hn))
  · exact .inr (.inl (only_cycle hD (by omega) (fun q hq hqs =>
      le_of_not_gt (fun hlt => he ⟨q, hq, hqs, hlt⟩))))

def Full (D : Digraph V) (S : Finset V) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ S.card →
    ∃ c : List V, Circuit D c ∧ c.toFinset ⊆ S ∧ c.length = k

section
omit [DecidableRel D.Adj]

omit [DecidableEq V] in
lemma as_cycle {c : List V} (h : Circuit D c) : CycleLength D c.length := by
  refine ⟨c.get, List.nodup_iff_injective_get.mp h.1, ?_⟩
  intro i
  haveI := i.neZero
  have hval : (finRotate c.length i).val = (i.val + 1) % c.length := by
    rw [finRotate_apply, Fin.add_def]
    change (i.val + 1 % c.length) % c.length = _
    rw [Nat.add_mod_mod]
  by_cases hi : i.val + 1 < c.length
  · have he : finRotate c.length i = ⟨i.val + 1, hi⟩ :=
      Fin.ext (hval.trans (Nat.mod_eq_of_lt hi))
    rw [he]
    exact List.isChain_iff_getElem.mp h.2.1 i.val hi
  · have hi' : i.val + 1 = c.length := by have := i.isLt; omega
    have he : finRotate c.length i = ⟨0, i.pos⟩ :=
      Fin.ext (by rw [hval, hi', Nat.mod_self])
    rw [he]
    apply (circuit_iff.mp h).2.2.2
    · rw [List.getLast?_eq_getElem?, show c.length - 1 = i.val by omega,
        List.getElem?_eq_getElem i.isLt]
      rfl
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem i.pos]
      rfl

omit [DecidableEq V] in
lemma circuit_rotate {c : List V} (h : Circuit D c) (i : ℕ) : Circuit D (c.rotate i) := by
  rw [List.rotate_eq_drop_append_take_mod]
  exact circuit_turn (by rw [List.take_append_drop]; exact h)

lemma initial {c : List V} (hc : Circuit D c) {k : ℕ} (hpos : 0 < k)
    (hle : k ≤ c.length) : (c.take k).Nodup ∧ (c.take k).IsChain D.Adj ∧
      (c.take k).head? = c.head? ∧ (c.take k).toFinset ⊆ c.toFinset ∧
      (c.take k).length = k := by
  refine ⟨hc.1.sublist (List.take_sublist _ _), hc.2.1.take k, ?_,
    fun _ hm => List.mem_toFinset.mpr ((List.take_sublist _ _).subset (List.mem_toFinset.mp hm)),
    by rw [List.length_take, min_eq_left hle]⟩
  cases k with
  | zero => omega
  | succ n => cases c <;> rfl

lemma segment {c : List V} (h : Circuit D c) {x : V} (hx : x ∈ c.toFinset)
    {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ c.length) :
    ∃ p : List V, p.Nodup ∧ p.IsChain D.Adj ∧ p.head? = some x ∧
      p.toFinset ⊆ c.toFinset ∧ p.length = k := by
  obtain ⟨r, hr, hs⟩ := from_vertex h rfl hx
  have hlen := congrArg Finset.card hs
  rw [List.card_toFinset, List.dedup_eq_self.mpr hr.1,
    List.card_toFinset, List.dedup_eq_self.mpr h.1] at hlen
  obtain ⟨hn, hc, hh, hsub, hsize⟩ := initial hr hk (by omega)
  exact ⟨_, hn, hc, hh, hs ▸ hsub, hsize⟩

lemma get_card {c : List V} (hc : c.Nodup) (P : V → Prop) [DecidablePred P] :
    (c.toFinset.filter P).card = (univ.filter (fun i => P (c.get i))).card := by
  have he : (univ.filter (fun i => P (c.get i))).image c.get = c.toFinset.filter P := by
    ext v
    simp only [mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_iff_get]
    exact ⟨fun ⟨i, hp, he⟩ => ⟨⟨i, he⟩, he ▸ hp⟩,
      fun ⟨⟨i, he⟩, hp⟩ => ⟨i, he.symm ▸ hp, he⟩⟩
  rw [← he, card_image_of_injective _ (List.nodup_iff_injective_get.mp hc)]

end

lemma offset_arc {c : List V} {x : V} (h : Circuit D c)
    (hd : c.length < degOn D c.toFinset x) {j : ℕ} (hj : j < c.length) :
    ∃ i : Fin c.length, D.Adj x (c.get i) ∧
      D.Adj (c.get ⟨(j + i.val) % c.length, Nat.mod_lt _ i.pos⟩) x := by
  let f := finCycle (⟨j, hj⟩ : Fin c.length)
  let A := univ.filter (fun i => D.Adj x (c.get i))
  let B := univ.filter (fun i => D.Adj (c.get i) x)
  have hsum : c.length < A.card + B.card := by
    rw [degOn, get_card h.1, get_card h.1] at hd
    exact hd
  have he : ¬ Disjoint (A.image f) B := by
    intro hdis
    have hle := card_le_univ ((A.image f) ∪ B)
    rw [card_union_of_disjoint hdis, card_image_of_injective _ f.injective, Fintype.card_fin] at hle
    exact hsum.not_ge hle
  rw [not_disjoint_iff] at he
  obtain ⟨w, hw, hw'⟩ := he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
  have hf : f i = ⟨(j + i.val) % c.length, Nat.mod_lt _ i.pos⟩ :=
    Fin.ext (by simp [f, Fin.add_def, Nat.add_comm])
  exact ⟨i, (mem_filter.mp hi).2, hf ▸ (mem_filter.mp hw').2⟩

lemma offset_segment {c : List V} {x : V} (h : Circuit D c)
    (hd : c.length < degOn D c.toFinset x) {j : ℕ} (hj : j < c.length) :
    ∃ p : List V, p.Nodup ∧ p.IsChain D.Adj ∧ p.toFinset ⊆ c.toFinset ∧
      p.length = j + 1 ∧ (∀ v ∈ p.head?, D.Adj x v) ∧ (∀ v ∈ p.getLast?, D.Adj v x) := by
  obtain ⟨i, hi, he⟩ := offset_arc h hd hj
  have hlen : j + 1 ≤ (c.rotate i.val).length := by rw [List.length_rotate]; omega
  obtain ⟨hn, hc, hh, hs, hl⟩ := initial (circuit_rotate h i.val) (by omega) hlen
  refine ⟨_, hn, hc, ?_, hl, ?_, ?_⟩
  · intro v hv
    exact List.mem_toFinset.mpr (List.mem_rotate.mp (List.mem_toFinset.mp (hs hv)))
  · rw [hh, List.head?_rotate i.isLt, List.getElem?_eq_getElem i.isLt]
    simpa using hi
  · rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel, List.getElem?_take_of_succ,
      List.getElem?_eq_getElem (show j < (c.rotate i.val).length by rw [List.length_rotate]; exact hj),
      List.getElem_rotate]
    simpa using he

lemma heavy_full {S C : Finset V} {x : V} (hD : Good D S)
    (hc : CircuitOn D C) (hx : x ∉ C) (hs : S = insert x C)
    (hd : S.card ≤ degOn D S x) : Full D S := by
  obtain ⟨c, hc, rfl⟩ := hc
  have hxS : x ∈ S := by rw [hs]; simp
  have hcard : S.card = c.length + 1 := by
    rw [hs, card_insert_of_notMem hx, List.card_toFinset, List.dedup_eq_self.mpr hc.1]
  have he : S.erase x = c.toFinset := by rw [hs, erase_insert hx]
  rw [degree_omit hxS (hD.loopless x) (hD.loopless x), he, hcard] at hd
  intro k hk hle
  have hj : k - 2 < c.length := by omega
  obtain ⟨p, hn, hp, hsub, hlen, hhead, hlast⟩ := offset_segment hc hd hj
  have hne : p ≠ [] := by intro hnil; rw [hnil] at hlen; simp at hlen
  have hnd : (x :: p).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => hx (hsub (List.mem_toFinset.mpr hm)), hn⟩
  have hch : Circuit D (x :: p) := by
    refine circuit_iff.mpr ⟨by simp, hnd, hp.cons hhead, ?_⟩
    rw [List.getLast?_cons_of_ne_nil hne]
    intro a ha b hb
    simp at hb
    subst b
    exact hlast a ha
  refine ⟨x :: p, hch, ?_, by rw [List.length_cons, hlen]; omega⟩
  rw [hs, List.toFinset_cons]
  exact insert_subset (by simp) (hsub.trans (subset_insert _ _))

def LightOut (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) (u : V) (p : List V) : Prop :=
  ∀ v ∈ p, v ∈ S ∧ degOn D S v < S.card ∧ D.Adj u v

section
omit [DecidableRel D.Adj]

omit [DecidableEq V] in
lemma max_packed {b p : List V} :
    ∃ l r, p = l ++ r ∧ Packed D b l ∧
      ∀ m t, r = m ++ t → ¬ Fits D b m := by
  classical
  have h : ∃ n, ∃ l r, p = l ++ r ∧ Packed D b l ∧ r.length = n :=
    ⟨p.length, [], p, rfl, .nil, rfl⟩
  obtain ⟨l, r, hr, hp, hn⟩ := Nat.find_spec h
  refine ⟨l, r, hr, hp, ?_⟩
  intro m t he hf
  obtain ⟨x, y, a, z, hs, ha, hz, hxa, hzy⟩ := hf
  have hm : m ≠ [] := by rintro rfl; simp at ha
  have hf' : Fits D b m := ⟨x, y, a, z, hs, ha, hz, hxa, hzy⟩
  have hmin := Nat.find_min' h ⟨l ++ m, t, by rw [hr, he, List.append_assoc],
    packed_append hp (by rw [← List.append_nil m]; exact .join hf' .nil), rfl⟩
  rw [he, List.length_append] at hn
  have := List.length_pos_iff.mpr hm
  omega

lemma cyclic_weave {c l : List V} {u : V}
    (hc : Circuit D c) (hh : c.head? = some u) (hp : l.Nodup)
    (hd : Disjoint c.toFinset l.toFinset) (hch : l.IsChain D.Adj)
    (h : Packed D (c ++ [u]) l) :
    CircuitOn D (c.toFinset ∪ l.toFinset) := by
  have hn : c ≠ [] := by rintro rfl; simp at hh
  have hbase : (c ++ [u]).IsChain D.Adj := hc.2.1.append (List.isChain_singleton _)
    (fun a ha b hb => by
      simp at hb
      subst b
      exact (circuit_iff.mp hc).2.2.2 a ha u (by rw [hh]; simp))
  obtain ⟨q, hq, hqc, hqh, hqt⟩ := weave hbase hch h
  rw [List.head?_append_of_ne_nil _ hn, hh] at hqh
  rw [List.getLast?_append_cons] at hqt
  obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp hqt
  have ht : t.Perm (c ++ l) := by
    have h' : (t ++ [u]).Perm (c ++ l ++ [u]) := hq.trans (by
      rw [List.append_assoc, List.append_assoc]
      exact List.perm_append_comm.append_left _)
    exact (List.perm_append_right_iff [u]).mp h'
  have htne : t ≠ [] := by
    intro he
    have hlen := ht.length_eq
    rw [he, List.length_nil, List.length_append] at hlen
    have hp := List.length_pos_iff.mpr hn
    omega
  have hnd := ht.nodup_iff.mpr (hc.1.append hp (fun _ hv hw =>
    disjoint_left.mp hd (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hw)))
  refine ⟨t, circuit_iff.mpr ⟨htne, hnd, hqc.left_of_append, ?_⟩, ?_⟩
  · rw [List.head?_append_of_ne_nil _ htne] at hqh
    rw [hqh]
    intro a ha b hb
    simp at hb
    subst b
    exact (List.isChain_append.mp hqc).2.2 a ha u (by simp)
  · rw [List.toFinset_eq_of_perm _ _ ht, List.toFinset_append]

omit [DecidableEq V] in
lemma slot_cut {c : List V} {u a b : V} (hh : c.head? = some u)
    (h : Slot (c ++ [u]) a b) : a ∈ c ∧ b ∈ c := by
  have hu := List.mem_of_head? hh
  obtain ⟨ha, hb⟩ := slot_mem h
  simp only [List.mem_append, List.mem_singleton] at ha hb
  exact ⟨ha.elim id (fun e => e.symm ▸ hu), hb.elim id (fun e => e.symm ▸ hu)⟩

omit [DecidableEq V] in
lemma list_walk {c : List V} {P : V → Prop} (hs : ∀ u ∈ c.head?, P u)
    (h : ∀ u v, Slot c u v → P u → P v) : ∀ v ∈ c, P v := by
  induction c with
  | nil => simp
  | cons a c ih =>
    have ha := hs a (by simp)
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ha
    · exact ih (fun w hw => h a w (slot_cons.mpr (.inl ⟨rfl, hw⟩)) ha)
        (fun u v he => h u v (slot_cons.mpr (.inr he))) v hv

end

lemma first_blocked {S : Finset V} {c : List V} {u x : V}
    (hD : Good D S) (hc : Circuit D c) (hh : c.head? = some u)
    (hs : c.toFinset ⊆ S) (hx : x ∈ S) (hn : x ∉ c)
    (hl : degOn D S x < S.card) (hu : D.Adj u x)
    (hno : ∀ a b, Slot (c ++ [u]) a b → D.Adj a x → ¬ D.Adj x b) :
    ∀ t ∈ c, D.Adj t x := by
  refine list_walk (c := c) (P := fun v => D.Adj v x) (by simpa [hh] using hu) ?_
  intro a b hab ha
  have hmem := slot_mem hab
  have he : D.Adj a b := by
    obtain ⟨l, r, e⟩ := hab
    have hc' := hc.2.1
    rw [e] at hc'
    exact (List.isChain_cons_cons.mp hc'.right_of_append).1
  have hne : x ≠ b := fun e => hn (e.symm ▸ hmem.2)
  have hadj := light_adj hD hx (hs (List.mem_toFinset.mpr hmem.2))
    (hs (List.mem_toFinset.mpr hmem.1)) hne hl (.inl ⟨ha, he⟩)
  have hab' : Slot (c ++ [u]) a b := by
    obtain ⟨l, r, e⟩ := hab
    exact ⟨l, r ++ [u], by rw [e, List.append_assoc]; rfl⟩
  exact hadj.resolve_left (hno a b hab' ha)

lemma dominate_rest {S : Finset V} {c r : List V} {u : V}
    (hD : Good D S) (hc : Circuit D c) (hh : c.head? = some u)
    (hs : c.toFinset ⊆ S) (hr : LightOut D S u r)
    (hd : Disjoint c.toFinset r.toFinset)
    (h : ∀ m t, r = m ++ t → ¬ Fits D (c ++ [u]) m) :
    ∀ x ∈ c, ∀ y ∈ r, D.Adj x y := by
  cases r with
  | nil => simp
  | cons v r =>
    have hfront : ∀ a ∈ c, D.Adj a v := by
      obtain ⟨hv, hl, huv⟩ := hr v (by simp)
      refine first_blocked hD hc hh hs hv
        (fun e => disjoint_left.mp hd (List.mem_toFinset.mpr e) (by simp)) hl huv ?_
      intro a b hab ha hb
      exact h [v] r rfl ⟨a, b, v, v, hab, rfl, rfl, ha, hb⟩
    intro x hx y hy
    obtain ⟨hyS, hyL, huy⟩ := hr y hy
    refine first_blocked hD hc hh hs hyS
      (fun e => disjoint_left.mp hd (List.mem_toFinset.mpr e) (List.mem_toFinset.mpr hy))
      hyL huy ?_ x hx
    intro a b hab _ hb
    obtain ⟨l, t, he⟩ := List.append_of_mem hy
    have hne : l ++ [y] ≠ [] := by simp
    have hhead : (l ++ [y]).head? = some v := by
      rw [← List.head?_append_of_ne_nil _ hne (l₂ := t)]
      rw [List.append_assoc, List.singleton_append, ← he]
      rfl
    exact h (l ++ [y]) t (by rw [List.append_assoc, List.singleton_append, he])
      ⟨a, b, v, y, hab, hhead, by rw [List.getLast?_append_cons]; rfl,
        hfront a (slot_cut hh hab).1, hb⟩

lemma insert_light {S C : Finset V} {p : List V} {u : V}
    (hD : Good D S) (hc : CircuitOn D C) (hu : u ∈ C) (hs : C ⊆ S)
    (hp : p.Nodup) (hch : p.IsChain D.Adj) (hr : LightOut D S u p)
    (hd : Disjoint C p.toFinset) :
    ∃ l r, p = l ++ r ∧ CircuitOn D (C ∪ l.toFinset) ∧
      ∀ x ∈ C ∪ l.toFinset, ∀ y ∈ r, D.Adj x y := by
  induction p using (measure (@List.length V)).wf.induction generalizing C with
  | h p ih =>
    obtain ⟨c, hc, he⟩ := hc
    obtain ⟨t, ht, htC⟩ := from_vertex hc he hu
    obtain ⟨l, r, rfl, hl, hno⟩ := max_packed (D := D) (b := (u :: t) ++ [u]) (p := p)
    by_cases hnil : l = []
    · subst l
      refine ⟨[], r, rfl, by simpa using (show CircuitOn D C from ⟨c, hc, he⟩), ?_⟩
      rw [List.toFinset_nil, union_empty, ← htC]
      exact fun x hx => dominate_rest hD ht rfl (htC ▸ hs) hr (htC ▸ hd) hno
        x (List.mem_toFinset.mp hx)
    have hd₁ : Disjoint C l.toFinset := by
      rw [List.toFinset_append] at hd
      exact hd.mono_right subset_union_left
    have hk := cyclic_weave ht rfl hp.of_append_left (htC ▸ hd₁) hch.left_of_append hl
    rw [htC] at hk
    have hsub : l.toFinset ⊆ S := fun x hx => (hr x
      (List.mem_append_left _ (List.mem_toFinset.mp hx))).1
    have hd₂ : Disjoint (C ∪ l.toFinset) r.toFinset := by
      rw [disjoint_left]
      intro x hx hy
      rcases mem_union.mp hx with hx | hx
      · exact disjoint_left.mp hd hx (List.mem_toFinset.mpr (List.mem_append_right _
          (List.mem_toFinset.mp hy)))
      · exact hp.disjoint (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
    have hlen : r.length < (l ++ r).length := by simp [List.length_pos_iff.mpr hnil]
    obtain ⟨m, n, e, hq, hdom⟩ := ih r hlen hk (mem_union_left _ hu)
      (union_subset hs hsub) hp.of_append_right hch.right_of_append
      (fun x hx => hr x (List.mem_append_right _ hx)) hd₂
    refine ⟨l ++ m, n, by rw [List.append_assoc, e], ?_, ?_⟩
    · rw [List.toFinset_append, ← union_assoc]
      exact hq
    · rw [List.toFinset_append, ← union_assoc]
      exact hdom

section
omit [DecidableRel D.Adj]

lemma fan_cycles {S C : Finset V} {p : List V} {z : V}
    (hc : CircuitOn D C) (hz : z ∈ C) (hp : p.Nodup) (hch : p.IsChain D.Adj)
    (hd : Disjoint C p.toFinset) (hs : S = C ∪ p.toFinset)
    (hfirst : ∀ a ∈ C, ∀ v ∈ p.dropLast, D.Adj a v)
    (hlast : ∀ v ∈ p.getLast?, D.Adj v z) (hn : 2 ≤ p.length) : Full D S := by
  obtain ⟨c, hc, rfl⟩ := hc
  intro k hk hle
  rw [hs, card_union_of_disjoint hd, List.card_toFinset, List.card_toFinset,
    List.dedup_eq_self.mpr hc.1, List.dedup_eq_self.mpr hp] at hle
  let j := min (k - 1) p.length
  have hj : 2 ≤ j := by unfold j; omega
  have hj' : j ≤ p.length := min_le_right _ _
  have hi : 1 ≤ k - j := by unfold j; omega
  have hcpos := List.length_pos_iff.mpr (circuit_iff.mp hc).1
  have hi' : k - j ≤ c.length := by unfold j; omega
  obtain ⟨q, hq, hqc, hqh, hqs, hql⟩ := segment hc hz hi hi'
  have hpne : p ≠ [] := by intro hnil; simp [hnil] at hn
  obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hpne)
  rw [ht] at hp hch hd hs hfirst hlast hj' hn
  let w := p.getLast hpne
  have hlen : t.length + 1 = p.length := by rw [ht]; simp
  let r := t.drop (p.length - j)
  have hr : r.length + 1 = j := by unfold r; rw [List.length_drop]; omega
  have hrne : r ≠ [] := by intro hnil; simp [hnil] at hr; omega
  have hsplit : t ++ [w] = t.take (p.length - j) ++ (r ++ [w]) := by
    rw [← List.append_assoc, show r = t.drop (p.length - j) from rfl, List.take_append_drop]
  rw [hsplit] at hp hch
  have hrs : (r ++ [w]).toFinset ⊆ (t ++ [w]).toFinset :=
    fun _ hm => List.mem_toFinset.mpr (by
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_toFinset.mp hm))
  have hqne : q ≠ [] := by intro hnil; simp [hnil] at hql; omega
  have hnd := hq.append hp.of_append_right (fun _ ha hb =>
    disjoint_left.mp hd (hqs (List.mem_toFinset.mpr ha)) (hrs (List.mem_toFinset.mpr hb)))
  have hchain := hqc.append hch.right_of_append (by
    intro a ha b hb
    rw [List.head?_append_of_ne_nil _ hrne] at hb
    have hm : b ∈ t := (List.drop_sublist _ _).subset (List.mem_of_mem_head? hb)
    exact hfirst a (hqs (List.mem_toFinset.mpr (List.mem_of_mem_getLast? ha))) b (by simpa using hm))
  refine ⟨q ++ (r ++ [w]), ⟨hnd, hchain, z, w,
    by rw [List.head?_append_of_ne_nil _ hqne, hqh],
    by rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_cons]; rfl,
    hlast w (by rw [List.getLast?_append_cons]; simp [w])⟩, ?_, ?_⟩
  · rw [hs, List.toFinset_append]
    exact union_subset (hqs.trans subset_union_left) (hrs.trans subset_union_right)
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

omit [DecidableEq V] in
lemma back_circuit {c : List V} (hc : Circuit D c) : Circuit (Back D) c.reverse := by
  obtain ⟨hn, hch, x, y, hx, hy, he⟩ := hc
  exact ⟨List.nodup_reverse.mpr hn, List.isChain_reverse.mpr hch, y, x,
    by simpa using hy, by simpa using hx, he⟩

lemma back_full {S : Finset V} (h : Full D S) : Full (Back D) S := by
  intro k hk hle
  obtain ⟨c, hc, hs, hl⟩ := h k hk hle
  exact ⟨c.reverse, back_circuit hc, by simpa using hs, by simpa using hl⟩

end

instance backDecidable (D : Digraph V) [DecidableRel D.Adj] : DecidableRel (Back D).Adj :=
  fun u v => inferInstanceAs (Decidable (D.Adj v u))

omit [DecidableEq V] in
lemma back_degree {S : Finset V} {u : V} : degOn (Back D) S u = degOn D S u := by
  exact Nat.add_comm _ _

lemma back_good {S : Finset V} (h : Good D S) : Good (Back D) S := by
  refine ⟨h.loopless, fun x hx y hy => back_on (h.strong y hy x hx), ?_⟩
  intro x hx hw
  rw [back_degree]
  obtain ⟨y, hy, he, hxy, hyx, z, hz, hc⟩ := hw
  exact h.heavy x hx ⟨y, hy, he, hyx, hxy, z, hz, hc.symm⟩

lemma fill_or_fan {S B : Finset V} {p : List V} {u z v : V}
    (hD : Good D S) (hc : CircuitOn D B) (hu : u ∈ B) (hz : z ∈ B)
    (hv : v ∉ B) (hvp : v ∉ p) (hvd : S.card ≤ degOn D S v)
    (hp : p.Nodup) (hch : (p ++ [v]).IsChain D.Adj)
    (hdis : Disjoint B p.toFinset) (hs : S = insert v (B ∪ p.toFinset))
    (hl : LightOut D S u p) (he : D.Adj v z) : Full D S := by
  have hB : B ⊆ S := by
    rw [hs]
    exact subset_union_left.trans (subset_insert _ _)
  obtain ⟨l, r, rfl, hK, hdom⟩ := insert_light hD hc hu hB hp hch.left_of_append hl hdis
  have hvK : v ∉ B ∪ l.toFinset := by
    intro hm
    exact (mem_union.mp hm).elim hv (fun e => hvp (List.mem_append_left _ (List.mem_toFinset.mp e)))
  cases r with
  | nil =>
    rw [List.append_nil] at hs
    exact heavy_full hD hK hvK hs hvd
  | cons w r =>
    have hnd : (w :: r ++ [v]).Nodup := by
      have hnd' : ((l ++ w :: r) ++ [v]).Nodup :=
        hp.append (by simp) (by simpa [List.disjoint_iff_ne] using hvp)
      rw [List.append_assoc] at hnd'
      exact hnd'.of_append_right
    have hpath : (w :: r ++ [v]).IsChain D.Adj := by
      rw [List.append_assoc] at hch
      exact hch.right_of_append
    have hd : Disjoint (B ∪ l.toFinset) (w :: r ++ [v]).toFinset := by
      rw [disjoint_left]
      intro x hx hy
      rcases List.mem_append.mp (List.mem_toFinset.mp hy) with hy | hy
      · rcases mem_union.mp hx with hx | hx
        · exact disjoint_left.mp hdis hx (List.mem_toFinset.mpr (List.mem_append_right _ hy))
        · exact hp.disjoint (List.mem_toFinset.mp hx) hy
      · rw [List.mem_singleton] at hy
        exact hvK (hy ▸ hx)
    refine fan_cycles hK (mem_union_left _ hz) hnd hpath hd ?_ ?_ ?_ (by simp)
    · rw [hs, List.toFinset_append, List.toFinset_append]
      ext x
      simp
      tauto
    · rw [List.dropLast_concat]
      exact hdom
    · rw [List.getLast?_append_cons]
      simpa using he

omit [DecidableEq V] in
lemma first_heavy {S : Finset V} {p : List V}
    (h : ∃ v ∈ p, S.card ≤ degOn D S v) :
    ∃ l v r, p = l ++ v :: r ∧ S.card ≤ degOn D S v ∧
      ∀ t ∈ l, degOn D S t < S.card := by
  induction p with
  | nil => simp at h
  | cons x p ih =>
    by_cases hx : S.card ≤ degOn D S x
    · exact ⟨[], x, p, rfl, hx, by simp⟩
    obtain ⟨v, hv, hdeg⟩ := h
    have hm := (List.mem_cons.mp hv).resolve_left (fun e => hx (e ▸ hdeg))
    obtain ⟨l, w, r, he, hd, hl⟩ := ih ⟨v, hm, hdeg⟩
    exact ⟨x :: l, w, r, by rw [he]; rfl, hd, fun t ht =>
      (List.mem_cons.mp ht).elim (fun e => e.symm ▸ lt_of_not_ge hx) (hl t)⟩

lemma uniform_out {S : Finset V} {b g : List V} {a z u : V}
    (hD : Good D S) (h : Circuit D (b ++ g)) (hh : b.head? = some z)
    (ht : b.getLast? = some a) (hu : u ∉ b ++ g)
    (hs : S = insert u (b ++ g).toFinset)
    (ha : D.Adj a u) (hz : D.Adj u z) (hg : ∀ v ∈ g, D.Adj u v)
    (hn : ¬ Full D S) : ∀ v ∈ g, degOn D S v < S.card := by
  intro v hv
  by_contra hlight
  obtain ⟨l, w, r, rfl, hw, hl⟩ := first_heavy ⟨v, hv, le_of_not_gt hlight⟩
  rw [← List.append_assoc] at h hs hu
  have hrot : Circuit D (w :: (r ++ b) ++ l) := by
    simpa only [List.cons_append, List.append_assoc] using
      (circuit_turn (l := b ++ l) (r := w :: r) h)
  have hdis : u ∉ w :: (r ++ b) ++ l := by
    simp only [List.mem_append, List.mem_cons, not_or] at hu ⊢
    tauto
  have hne : b ≠ [] := by rintro rfl; simp at hh
  have ht' : (r ++ b).getLast? = some a := by rw [List.getLast?_append_of_ne_nil _ hne, ht]
  have hn' : r ++ b ≠ [] := by simp [hne]
  let z' := (r ++ b).head hn'
  have hh' : (r ++ b).head? = some z' := List.head?_eq_some_head hn'
  have huz' : D.Adj u z' := by
    cases r with
    | nil =>
      rw [List.nil_append, hh] at hh'
      exact (Option.some.inj hh') ▸ hz
    | cons t r =>
      have he : t = z' := by simpa using hh'
      exact he ▸ hg t (by simp)
  have hvz' : D.Adj w z' := by
    have hchain : (w :: (r ++ b)).IsChain D.Adj := hrot.2.1.left_of_append
    exact (List.isChain_cons.mp hchain).1 z' (by rw [hh']; simp)
  have hnd : (r ++ b ++ [u]).Nodup := by
    have hrb : (r ++ b).Nodup := (List.nodup_cons.mp hrot.1.of_append_left).2
    have hnu : u ∉ r ++ b := fun e => hdis (List.mem_append_left _ (List.mem_cons_of_mem _ e))
    exact hrb.append (by simp) (by simpa [List.disjoint_iff_ne] using hnu)
  have hch : (r ++ b).IsChain D.Adj := (List.isChain_cons.mp hrot.2.1.left_of_append).2
  have hK : Circuit D (r ++ b ++ [u]) :=
    ⟨hnd, hch.append (List.isChain_singleton _) (by simpa [ht'] using ha),
      z', u, by rw [List.head?_append_of_ne_nil _ hn', hh'], by rw [List.getLast?_append_cons]; rfl, huz'⟩
  have hzK : z' ∈ (r ++ b ++ [u]).toFinset := List.mem_toFinset.mpr
    (List.mem_append_left _ (List.mem_of_head? hh'))
  have huK : u ∈ (r ++ b ++ [u]).toFinset := by simp
  have hwK : w ∉ (r ++ b ++ [u]).toFinset := by
    have hnm := (List.nodup_cons.mp hrot.1.of_append_left).1
    have hwu : w ≠ u := fun e => hdis (List.mem_append_left _ (List.mem_cons.mpr (.inl e.symm)))
    rw [List.mem_toFinset, List.mem_append, List.mem_singleton, not_or]
    exact ⟨hnm, hwu⟩
  have hwl : w ∉ l := fun e =>
    hrot.1.disjoint (List.mem_cons_self) e
  have hch' : (l ++ [w]).IsChain D.Adj := by
    have hchain := h.2.1
    rw [List.append_assoc] at hchain
    have hpre : (l ++ [w]).IsChain D.Adj := by
      have h' : ((l ++ [w]) ++ r).IsChain D.Adj := by simpa using hchain.right_of_append
      exact h'.left_of_append
    exact hpre
  have hsep : Disjoint (r ++ b ++ [u]).toFinset l.toFinset := by
    rw [disjoint_left]
    intro x hx hy
    rcases List.mem_append.mp (List.mem_toFinset.mp hx) with hx | hx
    · exact hrot.1.disjoint (List.mem_cons_of_mem _ hx) (List.mem_toFinset.mp hy)
    · rw [List.mem_singleton] at hx
      exact hdis (List.mem_append_right _ (hx ▸ List.mem_toFinset.mp hy))
  have hS : S = insert w ((r ++ b ++ [u]).toFinset ∪ l.toFinset) := by
    rw [hs]
    ext x
    simp
    tauto
  apply hn
  refine fill_or_fan hD ⟨_, hK, rfl⟩ huK hzK hwK hwl hw hrot.1.of_append_right hch'
    hsep hS ?_ hvz'
  intro x hx
  exact ⟨by rw [hS]; exact mem_insert_of_mem (mem_union_right _ (List.mem_toFinset.mpr hx)),
    hl x hx, hg x (List.mem_append_left _ hx)⟩

omit [DecidableRel D.Adj] in
lemma back_iff {S : Finset V} : Full (Back D) S ↔ Full D S :=
  ⟨fun h => back_full h, back_full⟩

lemma uniform_in {S : Finset V} {b g : List V} {a z u : V}
    (hD : Good D S) (h : Circuit D (b ++ g)) (hh : b.head? = some z)
    (ht : b.getLast? = some a) (hu : u ∉ b ++ g)
    (hs : S = insert u (b ++ g).toFinset)
    (ha : D.Adj a u) (hz : D.Adj u z) (hg : ∀ v ∈ g, D.Adj v u)
    (hn : ¬ Full D S) : ∀ v ∈ g, degOn D S v < S.card := by
  have hrev := back_circuit h
  rw [List.reverse_append] at hrev
  have hr := circuit_turn hrev
  have hmem : u ∉ b.reverse ++ g.reverse := by simpa using hu
  have he : S = insert u (b.reverse ++ g.reverse).toFinset := by
    simpa [List.toFinset_append] using hs
  have hc := uniform_out (back_good hD) hr (by simpa using ht) (by simpa using hh)
    hmem he hz ha (fun v hv => hg v (List.mem_reverse.mp hv))
    (fun h => hn (back_iff.mp h))
  intro v hv
  simpa [back_degree] using hc v (List.mem_reverse.mpr hv)

section
omit [DecidableRel D.Adj]

omit [DecidableEq V] in
lemma trimmed {p : List V} (hp : p.Nodup) (hch : p.IsChain D.Adj) {m : ℕ}
    (hm : 0 < m) (hle : m ≤ p.length) :
    ∃ r : List V, r.Nodup ∧ r.IsChain D.Adj ∧ r ⊆ p ∧ r.length = m ∧
      r.getLast? = p.getLast? := by
  let r := p.drop (p.length - m)
  have hr : r.length = m := by unfold r; rw [List.length_drop]; omega
  have hne : r ≠ [] := List.length_pos_iff.mp (by omega)
  have hsub := List.drop_sublist (p.length - m) p
  refine ⟨r, hp.sublist hsub, hch.drop _, hsub.subset, hr, ?_⟩
  conv_rhs => rw [← List.take_append_drop (p.length - m) p]
  exact (List.getLast?_append_of_ne_nil _ hne).symm

lemma before_u {B : Finset V} {u : V}
    (h : CircuitOn D B) (hu : u ∈ B) :
    ∃ c : List V, c.Nodup ∧ c.IsChain D.Adj ∧ c.toFinset = B ∧ c.getLast? = some u := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨r, hr, hs⟩ := from_vertex hc he hu
  have ht := circuit_turn (l := [u]) (r := r) hr
  refine ⟨r ++ [u], ht.1, ht.2.1, ?_, by rw [List.getLast?_append_cons]; rfl⟩
  rw [List.toFinset_append, union_comm, ← List.toFinset_append]
  exact hs

lemma terminal_cycle {S : Finset V} {c p q : List V} {u v : V}
    (hc : c.Nodup) (hch : c.IsChain D.Adj) (hu : c.getLast? = some u)
    (hp : (p ++ v :: q).Nodup) (hpath : (p ++ v :: q).IsChain D.Adj)
    (hd : Disjoint c.toFinset (p ++ v :: q).toFinset)
    (hs : S = c.toFinset ∪ (p ++ v :: q).toFinset)
    (ha : ∀ x ∈ p, D.Adj u x) (hv : D.Adj u v) (hvu : D.Adj v u)
    (hq : ∀ y ∈ q, ∀ x ∈ c, D.Adj y x) (hne : q ≠ []) : Full D S := by
  intro k hk hle
  rw [hs, card_union_of_disjoint hd, List.card_toFinset, List.card_toFinset,
    List.dedup_eq_self.mpr hc, List.dedup_eq_self.mpr hp] at hle
  have huc : u ∈ c := List.mem_of_getLast? hu
  have hcn : 0 < c.length := List.length_pos_iff.mpr (List.ne_nil_of_mem huc)
  by_cases hsmall : k ≤ p.length + 2
  · have hsplit : p ++ v :: q = (p ++ [v]) ++ q := by simp
    have hn : (p ++ [v]).Nodup := (hsplit ▸ hp : ((p ++ [v]) ++ q).Nodup).of_append_left
    have hchain : (p ++ [v]).IsChain D.Adj :=
      (hsplit ▸ hpath : ((p ++ [v]) ++ q).IsChain D.Adj).left_of_append
    obtain ⟨r, hr, hrc, hrs, hrl, hrt⟩ := trimmed hn hchain
      (m := k - 1) (by omega) (by simp; omega)
    have hsub : r ⊆ p ++ v :: q := fun x hx =>
      hsplit.symm ▸ List.mem_append_left q (hrs hx)
    have hne' : r ≠ [] := List.length_pos_iff.mp (by omega)
    have hhead : ∀ a ∈ r.head?, D.Adj u a := by
      intro a h
      rcases List.mem_append.mp (hrs (List.mem_of_mem_head? h)) with e | e
      · exact ha a e
      · rw [List.mem_singleton] at e
        exact e.symm ▸ hv
    have hnd : (u :: r).Nodup := List.nodup_cons.mpr
      ⟨fun e => disjoint_left.mp hd (List.mem_toFinset.mpr huc) (List.mem_toFinset.mpr (hsub e)), hr⟩
    have hlast : (u :: r).getLast? = some v := by
      rw [List.getLast?_cons_of_ne_nil hne', hrt, List.getLast?_append_cons]
      rfl
    refine ⟨u :: r, ⟨hnd, hrc.cons hhead, u, v, rfl, hlast, hvu⟩, ?_,
      by rw [List.length_cons, hrl]; omega⟩
    rw [hs, List.toFinset_cons]
    exact insert_subset (mem_union_left _ (List.mem_toFinset.mpr huc))
      (fun _ hm => mem_union_right _ (List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hm))))
  · let m := min (k - 1) (p ++ v :: q).length
    have hm : p.length + 1 < m := by
      have := List.length_pos_iff.mpr hne
      unfold m
      simp only [List.length_append, List.length_cons]
      omega
    have hm' : m ≤ (p ++ v :: q).length := min_le_right _ _
    have hi : 0 < k - m := by unfold m; omega
    have hi' : k - m ≤ c.length := by unfold m; omega
    obtain ⟨d, hd₁, hd₂, hd₃, hd₄, hd₅⟩ := trimmed hc hch hi hi'
    have hlen : 0 < m - (p.length + 1) := by omega
    have hle' : m - (p.length + 1) ≤ q.length := by
      simp only [List.length_append, List.length_cons] at hm'
      omega
    let r := q.take (m - (p.length + 1))
    have hrl : r.length = m - (p.length + 1) := by
      unfold r
      rw [List.length_take, min_eq_left hle']
    have hrne : r ≠ [] := List.length_pos_iff.mp (by omega)
    have hr : r.Sublist q := List.take_sublist _ _
    have hsub : (p ++ v :: r).Sublist (p ++ v :: q) :=
      (List.Sublist.refl p).append ((List.Sublist.refl [v]).append hr)
    have hhead : ∀ x ∈ (p ++ v :: r).head?, D.Adj u x := by
      intro a h
      rcases List.mem_append.mp (List.mem_of_mem_head? h) with ha' | ha'
      · exact ha a ha'
      · cases p with
        | nil => simp at h; exact h.symm ▸ hv
        | cons w p => simp at h; exact h.symm ▸ ha w (by simp)
    have hlast : ∀ x ∈ (p ++ v :: r).getLast?, ∀ y ∈ d.head?, D.Adj x y := by
      intro x hx y hy
      rw [List.getLast?_append_cons, List.getLast?_cons_of_ne_nil hrne] at hx
      exact hq x (hr.subset (List.mem_of_mem_getLast? hx)) y (hd₃ (List.mem_of_mem_head? hy))
    have hnd := hd₁.append (hp.sublist hsub) (fun _ hx hy =>
      disjoint_left.mp hd (List.mem_toFinset.mpr (hd₃ hx))
        (List.mem_toFinset.mpr (hsub.subset hy)))
    have hpath' : (p ++ v :: r).IsChain D.Adj := by
      have hh : (p ++ v :: q) = (p ++ v :: r) ++ q.drop (m - (p.length + 1)) := by
        rw [List.append_assoc, List.cons_append, show r = q.take (m - (p.length + 1)) from rfl, List.take_append_drop]
      rw [hh] at hpath
      exact hpath.left_of_append
    have hdne : d ≠ [] := List.length_pos_iff.mp (by omega)
    have hchain := hd₂.append hpath' (by rw [hd₅, hu]; simpa using hhead)
    refine ⟨d ++ (p ++ v :: r), circuit_iff.mpr ⟨by simp [hdne], hnd, hchain, ?_⟩, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hdne,
        List.getLast?_append_of_ne_nil _ (by simp)]
      exact hlast
    · rw [hs, List.toFinset_append]
      exact union_subset
        (fun _ hx => mem_union_left _ (List.mem_toFinset.mpr (hd₃ (List.mem_toFinset.mp hx))))
        (fun _ hx => mem_union_right _ (List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx))))
    · simp only [List.length_append, List.length_cons]
      omega

end

lemma reverse_insert {S B : Finset V} {q : List V} {u : V}
    (hD : Good D S) (hc : CircuitOn D B) (hu : u ∈ B) (hs : B ⊆ S)
    (hp : q.Nodup) (hch : q.IsChain D.Adj) (hr : LightOut (Back D) S u q)
    (hd : Disjoint B q.toFinset) :
    ∃ l r, q = l ++ r ∧ CircuitOn D (B ∪ r.toFinset) ∧
      ∀ x ∈ B ∪ r.toFinset, ∀ y ∈ l, D.Adj y x := by
  obtain ⟨c, hc, he⟩ := hc
  have hb : CircuitOn (Back D) B := ⟨c.reverse, back_circuit hc, by simpa using he⟩
  have hq : q.reverse.IsChain (Back D).Adj := List.isChain_reverse.mpr hch
  obtain ⟨l, r, hsplit, hK, hdom⟩ := insert_light (back_good hD) hb hu hs
    (List.nodup_reverse.mpr hp) hq (fun x hx => hr x (List.mem_reverse.mp hx)) (by simpa using hd)
  have he' := congrArg List.reverse hsplit
  rw [List.reverse_reverse, List.reverse_append] at he'
  obtain ⟨p, hp', hps⟩ := hK
  refine ⟨r.reverse, l.reverse, he', ⟨p.reverse, back_circuit hp', by simpa using hps⟩, ?_⟩
  intro x hx y hy
  exact hdom x (by simpa using hx) y (List.mem_reverse.mp hy)

lemma final_left {S B : Finset V} {p : List V} {u v z : V}
    (hD : Good D S) (hc : CircuitOn D B) (hu : u ∈ B)
    (hp : (p ++ [v]).Nodup) (hch : (p ++ [v]).IsChain D.Adj)
    (hd : Disjoint B (p ++ [v]).toFinset) (hs : S = B ∪ (p ++ [v]).toFinset)
    (hl : LightOut D S u p) (hv : S.card ≤ degOn D S v)
    (hz : z ∈ B) (he : D.Adj v z) : Full D S := by
  have hp' := hp.of_append_left
  have hvp : v ∉ p := fun h => hp.disjoint h (by simp)
  have hvB : v ∉ B := fun h => disjoint_left.mp hd h (by simp)
  have hdis : Disjoint B p.toFinset := hd.mono_right (by rw [List.toFinset_append]; exact subset_union_left)
  have hs' : S = insert v (B ∪ p.toFinset) := by
    rw [hs]
    ext x
    simp
  exact fill_or_fan hD hc hu hz hvB hvp hv hp' hch hdis hs' hl he

lemma two_segments {S B : Finset V} {p q : List V} {u v z : V}
    (hD : Good D S) (hc : CircuitOn D B) (hu : u ∈ B)
    (hp : (p ++ v :: q).Nodup) (hch : (p ++ v :: q).IsChain D.Adj)
    (hd : Disjoint B (p ++ v :: q).toFinset)
    (hs : S = B ∪ (p ++ v :: q).toFinset)
    (hl : LightOut D S u p) (hr : LightOut (Back D) S u q)
    (huv : D.Adj u v) (hvu : D.Adj v u)
    (hv : S.card ≤ degOn D S v)
    (hz : z ∈ B) (he : ∀ x ∈ (v :: q).getLast?, D.Adj x z) : Full D S := by
  have hB : B ⊆ S := by rw [hs]; exact subset_union_left
  have hpB : Disjoint B p.toFinset :=
    hd.mono_right (by rw [List.toFinset_append]; exact subset_union_left)
  obtain ⟨l, r, rfl, hK, _⟩ := insert_light hD hc hu hB hp.of_append_left
    hch.left_of_append hl hpB
  rw [List.append_assoc] at hp hch hd hs
  let K := B ∪ l.toFinset
  have huK : u ∈ K := mem_union_left _ hu
  have hzK : z ∈ K := mem_union_left _ hz
  have hdK : Disjoint K (r ++ v :: q).toFinset := by
    rw [disjoint_left]
    intro x hx hy
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp hd hx (List.mem_toFinset.mpr
        (List.mem_append_right _ (List.mem_toFinset.mp hy)))
    · exact hp.disjoint (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  have hsK : S = K ∪ (r ++ v :: q).toFinset := by
    rw [hs, List.toFinset_append, ← union_assoc]
  have hsK' : K ⊆ S := by rw [hsK]; exact subset_union_left
  have hdq : Disjoint K q.toFinset := by
    apply hdK.mono_right
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx)))
  have hq := (List.nodup_cons.mp hp.of_append_right.of_append_right).2
  have hqch := (List.isChain_cons.mp hch.right_of_append.right_of_append).2
  obtain ⟨m, n, rfl, hL, hdom⟩ := reverse_insert hD hK huK hsK' hq hqch hr hdq
  have hsplit : r ++ v :: (m ++ n) = (r ++ v :: m) ++ n := by simp
  rw [hsplit] at hdK hsK
  have hdL : Disjoint (K ∪ n.toFinset) (r ++ v :: m).toFinset := by
    rw [disjoint_left]
    intro x hx hy
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp hdK hx (List.mem_toFinset.mpr
        (List.mem_append_left _ (List.mem_toFinset.mp hy)))
    · have hnd : ((r ++ v :: m) ++ n).Nodup := by
        rw [← hsplit]
        exact hp.of_append_right
      exact hnd.disjoint (List.mem_toFinset.mp hy) (List.mem_toFinset.mp hx)
  have hsL : S = (K ∪ n.toFinset) ∪ (r ++ v :: m).toFinset := by
    rw [hsK, List.toFinset_append]
    ac_rfl
  have hr' : LightOut D S u r := fun x hx => hl x (List.mem_append_right _ hx)
  have hnd : (r ++ v :: m).Nodup := by
    have ht := hp.of_append_right
    rw [hsplit] at ht
    exact ht.of_append_left
  have hpath : (r ++ v :: m).IsChain D.Adj := by
    have ht := hch.right_of_append
    rw [hsplit] at ht
    exact ht.left_of_append
  have huL : u ∈ K ∪ n.toFinset := mem_union_left _ huK
  by_cases hm : m = []
  · subst m
    have hz' : ∃ w ∈ K ∪ n.toFinset, D.Adj v w := by
      cases n with
      | nil => exact ⟨z, mem_union_left _ hzK, he _ (by simp)⟩
      | cons w t =>
        exact ⟨w, mem_union_right _ (by simp), (List.isChain_cons_cons.mp
          hch.right_of_append.right_of_append).1⟩
    obtain ⟨w, hw, hvw⟩ := hz'
    exact final_left hD hL huL hnd hpath hdL hsL hr' hv hw hvw
  · obtain ⟨c, hc, hcc, hec, huc⟩ := before_u hL huL
    rw [← hec] at hdL hsL
    exact terminal_cycle hc hcc huc hnd hpath hdL hsL
      (fun x hx => (hr' x hx).2.2) huv hvu
      (fun y hy x hx => hdom x (hec ▸ List.mem_toFinset.mpr hx) y hy) hm

lemma leading {S : Finset V} {u v : V} {r : List V}
    (hD : Good D S) (hu : u ∈ S) (hl : degOn D S u < S.card)
    (hne : u ∉ v :: r) (hs : (v :: r).toFinset ⊆ S)
    (hch : (v :: r).IsChain D.Adj) (hv : D.Adj v u) :
    ∃ m t, r = m ++ t ∧ (∀ x ∈ m, D.Adj x u ∧ ¬ D.Adj u x) ∧
      (∀ x ∈ t.head?, D.Adj u x) := by
  induction r generalizing v with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons y r ih =>
    by_cases hy : D.Adj u y
    · exact ⟨[], y :: r, rfl, by simp, by simpa using hy⟩
    have hys : y ∈ S := hs (by simp)
    have hvs : v ∈ S := hs (by simp)
    have huy : u ≠ y := fun e => hne (by simp [e])
    have hyu : D.Adj y u :=
      (light_adj hD hu hys hvs huy hl (.inl ⟨hv, (List.isChain_cons_cons.mp hch).1⟩)).resolve_left hy
    have hs' : (y :: r).toFinset ⊆ S := fun x hx =>
      hs (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx)))
    obtain ⟨m, t, e, h₁, h₂⟩ := ih (v := y)
      (fun he => hne (List.mem_cons_of_mem _ he)) hs' (List.isChain_cons_cons.mp hch).2 hyu
    refine ⟨y :: m, t, by rw [e]; rfl, ?_, h₂⟩
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun he => he.symm ▸ And.intro hyu hy) (h₁ x)

lemma two_sides {S : Finset V} {u v : V} {r : List V}
    (hD : Good D S) (hu : u ∈ S) (hl : degOn D S u < S.card)
    (hne : u ∉ v :: r) (hs : (v :: r).toFinset ⊆ S)
    (hc : Circuit D (v :: r)) (huv : D.Adj u v) (hvu : D.Adj v u) :
    ∃ m b l, r = m ++ b ++ l ∧
      (∀ x ∈ m, D.Adj x u) ∧ (∀ x ∈ l, D.Adj u x) ∧
      (∀ x ∈ b.head?, D.Adj u x) ∧ (∀ x ∈ b.getLast?, D.Adj x u) := by
  obtain ⟨m, t, rfl, hm, hhead⟩ := leading hD hu hl hne hs hc.2.1 hvu
  have hsub : (v :: t.reverse).toFinset ⊆ S := by
    intro x hx
    apply hs
    rw [List.mem_toFinset] at hx ⊢
    simp at hx ⊢
    tauto
  have hne' : u ∉ v :: t.reverse := by
    simp at hne ⊢
    exact ⟨hne.1, hne.2.2⟩
  have hrev := back_circuit hc
  rw [List.reverse_cons, List.reverse_append] at hrev
  have hturn : Circuit (Back D) (v :: t.reverse ++ m.reverse) :=
    circuit_turn (l := t.reverse ++ m.reverse) (r := [v]) hrev
  rw [List.cons_append] at hturn
  have hlight : degOn (Back D) S u < S.card := by rw [back_degree]; exact hl
  obtain ⟨l, b, he, hl', hb⟩ := leading (back_good hD) hu hlight hne' hsub
    hturn.2.1.left_of_append huv
  have hsplit : t = b.reverse ++ l.reverse := by
    have e := congrArg List.reverse he
    simpa using e
  refine ⟨m, b.reverse, l.reverse, by rw [hsplit, List.append_assoc],
    fun x hx => (hm x hx).1, fun x hx => (hl' x (List.mem_reverse.mp hx)).1, ?_, ?_⟩
  · intro x hx
    apply hhead
    rw [hsplit]
    exact List.mem_head?_append_of_mem_head? hx
  · rw [List.getLast?_reverse]
    exact hb

lemma heavy_mid {S : Finset V} {u v : V} {m b l : List V}
    (hD : Good D S) (hc : Circuit D (v :: (m ++ b ++ l)))
    (hs : S = insert u (v :: (m ++ b ++ l)).toFinset)
    (hu : u ∉ v :: (m ++ b ++ l)) (hd : S.card ≤ degOn D S v)
    (huv : D.Adj u v) (hvu : D.Adj v u)
    (hm : ∀ x ∈ m, D.Adj x u) (hl : ∀ x ∈ l, D.Adj u x)
    (hhead : ∀ x ∈ b.head?, D.Adj u x) (htail : ∀ x ∈ b.getLast?, D.Adj x u) :
    Full D S := by
  have hrot : Circuit D (b ++ (l ++ v :: m)) := by
    rw [show v :: (m ++ b ++ l) = (v :: m) ++ (b ++ l) by simp] at hc
    simpa only [List.append_assoc] using circuit_turn hc
  have hs' : S = insert u (b ++ (l ++ v :: m)).toFinset := by
    rw [hs]
    ext x
    simp
    tauto
  have hu' : u ∉ b ++ (l ++ v :: m) := by
    simp at hu ⊢
    tauto
  have hpath := hrot.2.1.right_of_append
  have hnd := hrot.1.of_append_right
  by_cases hb : b = []
  · subst b
    rw [List.nil_append] at hu' hs'
    by_cases hmne : m = []
    · subst m
      have hlne : l ≠ [] := by
        intro he
        subst l
        exact hD.loopless v ((circuit_iff.mp hc).2.2.2 v (by simp) v (by simp))
      apply back_iff.mp
      have hr : (v :: l.reverse).IsChain (Back D).Adj := by
        have hrev : (l ++ [v]).reverse.IsChain (Back D).Adj := List.isChain_reverse.mpr hpath
        simpa using hrev
      have hdn : (v :: l.reverse).Nodup := by
        have hrev := List.nodup_reverse.mpr hnd
        simpa using hrev
      have hsub : Disjoint [u].toFinset (v :: l.reverse).toFinset := by
        simp at hu'
        simp [hu']
      have hs'' : S = [u].toFinset ∪ (v :: l.reverse).toFinset := by
        rw [hs']
        ext x
        simp
        tauto
      exact terminal_cycle (D := Back D) (c := [u]) (p := []) (q := l.reverse)
        (by simp) (List.isChain_singleton _) rfl hdn hr hsub hs'' (by simp) hvu huv
        (fun y hy x hx => by simp at hx; subst x; exact hl y (List.mem_reverse.mp hy))
        (by simpa using hlne)
    have hsub : Disjoint [u].toFinset (l ++ v :: m).toFinset := by
      simp at hu' ⊢
      tauto
    have hs'' : S = [u].toFinset ∪ (l ++ v :: m).toFinset := by
      rw [hs']
      ext x
      simp
      tauto
    exact terminal_cycle (c := [u]) (by simp) (List.isChain_singleton _) rfl hnd hpath
      hsub hs'' hl huv hvu (fun y hy x hx => by simp at hx; subst x; exact hm y hy) hmne
  have hz := List.head?_eq_some_head hb
  have ha := List.getLast?_eq_some_getLast hb
  have huz := hhead (b.head hb) (by rw [hz]; simp)
  have hau := htail (b.getLast hb) (by rw [ha]; simp)
  by_contra hn
  have hfl : ∀ x ∈ l, degOn D S x < S.card := by
    have e : v :: (m ++ b ++ l) = (v :: m ++ b) ++ l := by simp
    rw [e] at hc hs hu
    exact uniform_out hD hc rfl (by rw [List.getLast?_append_of_ne_nil _ hb, ha]) hu hs hau huv hl hn
  have hfm : ∀ x ∈ m, degOn D S x < S.card := by
    have e : b ++ (l ++ v :: m) = (b ++ l ++ [v]) ++ m := by simp
    rw [e] at hrot hs' hu'
    exact uniform_in hD hrot (by rw [List.append_assoc, List.head?_append_of_ne_nil _ hb, hz])
      (by rw [List.getLast?_append_cons]; rfl) hu' hs' hvu huz hm hn
  have hndB : (b ++ [u]).Nodup := by
    have huB : u ∉ b := fun e => hu' (List.mem_append_left _ e)
    exact hrot.1.of_append_left.append (by simp) (by simpa [List.disjoint_iff_ne] using huB)
  have hB : Circuit D (b ++ [u]) :=
    ⟨hndB, hrot.2.1.left_of_append.append (List.isChain_singleton _) (by simpa [ha] using hau),
      _, u, by rw [List.head?_append_of_ne_nil _ hb, hz], by rw [List.getLast?_append_cons]; rfl, huz⟩
  have hdB : Disjoint (b ++ [u]).toFinset (l ++ v :: m).toFinset := by
    rw [disjoint_left]
    intro x hx hy
    rcases List.mem_append.mp (List.mem_toFinset.mp hx) with hx | hx
    · exact hrot.1.disjoint hx (List.mem_toFinset.mp hy)
    · rw [List.mem_singleton] at hx
      exact hu' (List.mem_append_right _ (hx ▸ List.mem_toFinset.mp hy))
  have hsB : S = (b ++ [u]).toFinset ∪ (l ++ v :: m).toFinset := by
    rw [hs']
    ext x
    simp
    tauto
  have hzu : b.head hb ∈ (b ++ [u]).toFinset :=
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_of_head? hz))
  have huB : u ∈ (b ++ [u]).toFinset := by simp
  have ht : ∀ x ∈ (v :: m).getLast?, D.Adj x (b.head hb) := by
    intro x hx
    have he := (circuit_iff.mp hrot).2.2.2
    apply he x
    · rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_cons]
      exact hx
    · rw [List.head?_append_of_ne_nil _ hb, hz]
      simp
  apply hn
  refine two_segments hD ⟨_, hB, rfl⟩ huB hnd hpath hdB hsB ?_ ?_ huv hvu hd hzu ht
  · intro x hx
    exact ⟨by rw [hsB]; exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_left _ hx)),
      hfl x hx, hl x hx⟩
  · intro x hx
    exact ⟨by rw [hsB]; exact mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_cons_of_mem _ hx))), by rw [back_degree]; exact hfm x hx,
      hm x hx⟩

lemma heavy_neighbor {S C : Finset V} {u v : V}
    (hD : Good D S) (hc : CircuitOn D C) (hs : S = insert u C)
    (hu : u ∉ C) (hv : v ∈ C) (hl : degOn D S u < S.card)
    (hd : S.card ≤ degOn D S v) (huv : D.Adj u v) (hvu : D.Adj v u) : Full D S := by
  obtain ⟨c, hc, hcs⟩ := hc
  obtain ⟨r, hr, he⟩ := from_vertex hc hcs hv
  rw [← he] at hs hu
  have hne : u ∉ v :: r := fun h => hu (List.mem_toFinset.mpr h)
  have hsub : (v :: r).toFinset ⊆ S := by rw [hs]; exact subset_insert _ _
  have huS : u ∈ S := by rw [hs]; simp
  obtain ⟨m, b, l, rfl, hm, hl', hh, ht⟩ :=
    two_sides hD huS hl hne hsub hr huv hvu
  exact heavy_mid hD hr hs hne hd huv hvu hm hl' hh ht

omit [DecidableRel D.Adj] in
lemma circuit_strong {C : Finset V} {x y : V}
    (h : CircuitOn D C) (hx : x ∈ C) (hy : y ∈ C) : On D C x y := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨r, hr, hs⟩ := from_vertex hc he hx
  by_cases hxy : x = y
  · subst y
    exact on_unit hx
  rw [← hs] at hy
  obtain ⟨l, t, rfl⟩ := List.append_of_mem
    ((List.mem_cons.mp (List.mem_toFinset.mp hy)).resolve_left (Ne.symm hxy))
  rw [show x :: (l ++ y :: t) = (x :: l ++ [y]) ++ t by simp] at hr hs
  refine ⟨x :: l ++ [y], rfl, by rw [List.getLast?_append_cons]; rfl,
    hr.1.of_append_left, hr.2.1.left_of_append, ?_⟩
  rw [← hs]
  exact fun _ hv => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hv))

omit [DecidableRel D.Adj] [DecidableEq V] in
lemma transfer_pair {S C : Finset V} {x : V} (h : C ⊆ S)
    (hp : PairOn D C x) : PairOn D S x := by
  obtain ⟨y, hy, hne, hxy, hyx, z, hz, he⟩ := hp
  exact ⟨y, h hy, hne, hxy, hyx, z, h hz, he⟩

lemma remove_degree {S C : Finset V} {u x : V}
    (hu : u ∉ C) (hs : S = insert u C) :
    degOn D S x = degOn D C x + (if D.Adj u x then 1 else 0) + (if D.Adj x u then 1 else 0) := by
  have h (P : V → Prop) [DecidablePred P] :
      (S.filter P).card = (C.filter P).card + (if P u then 1 else 0) := by
    rw [hs, filter_insert]
    split
    · rw [card_insert_of_notMem (fun hm => hu (mem_filter.mp hm).1)]
    · simp
  rw [degOn, h, h, degOn]
  omega

lemma delete_light {S C : Finset V} {u : V}
    (hD : Good D S) (hc : CircuitOn D C) (hs : S = insert u C) (hu : u ∉ C)
    (hl : degOn D S u < S.card) (hn : ¬ Full D S) : Good D C := by
  have hsub : C ⊆ S := by rw [hs]; exact subset_insert _ _
  have hcard : S.card = C.card + 1 := by rw [hs, card_insert_of_notMem hu]
  refine ⟨hD.loopless, fun x hx y hy => circuit_strong hc hx hy, ?_⟩
  intro x hx hp
  have hh := hD.heavy x (hsub hx) (transfer_pair hsub hp)
  have hno : ¬ (D.Adj u x ∧ D.Adj x u) :=
    fun h => hn (heavy_neighbor hD hc hs hu hx hl hh h.1 h.2)
  rw [remove_degree hu hs, hcard] at hh
  by_cases he : D.Adj u x
  · rw [if_pos he, if_neg (fun e => hno ⟨he, e⟩)] at hh
    omega
  · rw [if_neg he] at hh
    split at hh <;> omega

lemma no_pair_sum {C : Finset V} {x y : V} (hc : LocalOn D C)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) (hxy : ¬ D.Adj x y)
    (hyx : ¬ D.Adj y x) (h0 : ∀ z, ¬ D.Adj z z) :
    degOn D C x + degOn D C y ≤ 2 * (C.card - 2) := by
  have hy' : y ∈ C.erase x := mem_erase.mpr ⟨hne.symm, hy⟩
  rw [degree_omit hx (h0 x) (h0 x), degree_omit hx hyx hxy,
    degree_omit hy' hxy hyx, degree_omit hy' (h0 y) (h0 y)]
  let R := (C.erase x).erase y
  have hcard : R.card = C.card - 2 := by
    unfold R
    rw [card_erase_of_mem hy', card_erase_of_mem hx]
    omega
  have hsum (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
      (h : ∀ w ∈ R, P w → Q w → False) :
      (R.filter P).card + (R.filter Q).card ≤ R.card := by
    have hd : Disjoint (R.filter P) (R.filter Q) := disjoint_left.mpr
      (fun w hw hw' => h w (mem_filter.mp hw).1 (mem_filter.mp hw).2 (mem_filter.mp hw').2)
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hsub : R ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
  have h₁ := hsum (D.Adj x) (D.Adj y) (fun w hw a b =>
    hc x hx ⟨y, hy, hne, hxy, hyx, w, hsub hw, .inr ⟨a, b⟩⟩)
  have h₂ := hsum (fun w => D.Adj w x) (fun w => D.Adj w y) (fun w hw a b =>
    hc x hx ⟨y, hy, hne, hxy, hyx, w, hsub hw, .inl ⟨a, b⟩⟩)
  change degOn D R x + degOn D R y ≤ _
  unfold degOn
  omega

lemma lift_local {S C : Finset V} {u : V}
    (hD : Good D S) (hs : S = insert u C) (hu : u ∉ C)
    (hl : degOn D S u < S.card) (hc : LocalOn D C) : LocalOn D S := by
  intro x hx h
  have hd := hD.heavy x hx h
  obtain ⟨y, hy, hne, hxy, hyx, z, hz, he⟩ := h
  have hd' := hD.heavy y hy ⟨x, hx, hne.symm, hyx, hxy, z, hz, he.imp And.symm And.symm⟩
  have hxC : x ∈ C := by
    rw [hs] at hx
    exact (mem_insert.mp hx).resolve_left (fun e => hl.not_ge (e ▸ hd))
  have hyC : y ∈ C := by
    rw [hs] at hy
    exact (mem_insert.mp hy).resolve_left (fun e => hl.not_ge (e ▸ hd'))
  have hpos := one_lt_card.mpr ⟨x, hxC, y, hyC, hne⟩
  have hsum := no_pair_sum hc hxC hyC hne hxy hyx hD.loopless
  have hcard : S.card = C.card + 1 := by rw [hs, card_insert_of_notMem hu]
  rw [remove_degree hu hs, hcard] at hd hd'
  split at hd <;> split at hd <;> split at hd' <;> split at hd' <;> omega

lemma lift_full {S C : Finset V} {u : V}
    (hD : Good D S) (hc : CircuitOn D C) (hs : S = insert u C) (hu : u ∉ C)
    (hn : 3 ≤ C.card) (hp : Full D C) : Full D S := by
  intro k hk hle
  have hcard : S.card = C.card + 1 := by rw [hs, card_insert_of_notMem hu]
  by_cases h : k ≤ C.card
  · obtain ⟨c, hc', he, hl⟩ := hp k hk h
    exact ⟨c, hc', he.trans (by rw [hs]; exact subset_insert _ _), hl⟩
  obtain ⟨c, hc', he⟩ := hamilton hD (by omega)
  have hlen := congrArg Finset.card he
  rw [List.card_toFinset, List.dedup_eq_self.mpr hc'.1] at hlen
  exact ⟨c, hc', he.subset, by omega⟩

section
omit [DecidableRel D.Adj]

omit [DecidableEq V] in
lemma alternating_path {p q : List V} (h : p.length = q.length)
    (h₁ : ∀ x ∈ p, ∀ y ∈ q, D.Adj x y)
    (h₂ : ∀ y ∈ q, ∀ x ∈ p, D.Adj y x) :
    ∃ l : List V, l.Perm (p ++ q) ∧ l.IsChain D.Adj ∧
      l.head? = p.head? ∧ l.getLast? = q.getLast? := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact ⟨[], .refl _, .nil, rfl, rfl⟩
    | cons y q => simp at h
  | cons x p ih =>
    cases q with
    | nil => simp at h
    | cons y q =>
      have hlen : p.length = q.length := by simpa using h
      obtain ⟨l, hl, hch, hh, ht⟩ := ih hlen
        (fun a ha b hb => h₁ a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        (fun a ha b hb => h₂ a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      refine ⟨x :: y :: l, (hl.cons y |>.trans List.perm_middle.symm).cons x,
        List.isChain_cons_cons.mpr ⟨h₁ x (by simp) y (by simp), hch.cons ?_⟩, rfl, ?_⟩
      · intro z hz
        rw [hh] at hz
        exact h₂ y (by simp) z (List.mem_cons_of_mem _ (List.mem_of_mem_head? hz))
      · rw [List.getLast?_cons_cons, List.getLast?_cons, List.getLast?_cons, ht]

lemma select_first {A : Finset V} {x : V} {k : ℕ}
    (hx : x ∈ A) (hk : 1 ≤ k) (hle : k ≤ A.card) :
    ∃ p : List V, p.Nodup ∧ p.toFinset ⊆ A ∧ p.length = k ∧ p.head? = some x := by
  let r := (A.erase x).toList
  have hr : r.length = A.card - 1 := by simp [r, card_erase_of_mem hx]
  refine ⟨x :: r.take (k - 1), List.nodup_cons.mpr ⟨?_, ?_⟩, ?_, ?_, rfl⟩
  · intro hm
    have hm' := (List.take_sublist _ _).subset hm
    simp [r] at hm'
  · exact (nodup_toList _).sublist (List.take_sublist _ _)
  · rw [List.toFinset_cons]
    apply insert_subset hx
    intro y hy
    have hm := (List.take_sublist _ _).subset (List.mem_toFinset.mp hy)
    exact (mem_erase.mp (mem_toList.mp hm)).2
  · rw [List.length_cons, List.length_take, hr]
    omega

lemma balanced_path {A B : Finset V} {x y : V} {k : ℕ}
    (hx : x ∈ A) (hy : y ∈ B) (hd : Disjoint A B) (hk : 1 ≤ k)
    (ha : k ≤ A.card) (hb : k ≤ B.card)
    (h₁ : ∀ a ∈ A, ∀ b ∈ B, D.Adj a b)
    (h₂ : ∀ b ∈ B, ∀ a ∈ A, D.Adj b a) :
    ∃ p : List V, p.Nodup ∧ p.IsChain D.Adj ∧ p.toFinset ⊆ A ∪ B ∧
      p.length = 2 * k ∧ p.head? = some x ∧ p.getLast? = some y := by
  obtain ⟨p, hp, hps, hpl, hph⟩ := select_first hx hk ha
  obtain ⟨q, hq, hqs, hql, hqh⟩ := select_first hy hk hb
  have hq' : q.reverse.toFinset ⊆ B := by simpa using hqs
  obtain ⟨l, hl, hc, hh, ht⟩ := alternating_path (p := p) (q := q.reverse)
    (by rw [List.length_reverse, hpl, hql])
    (fun a ha b hb => h₁ a (hps (List.mem_toFinset.mpr ha)) b (hq' (List.mem_toFinset.mpr hb)))
    (fun b hb a ha => h₂ b (hq' (List.mem_toFinset.mpr hb)) a (hps (List.mem_toFinset.mpr ha)))
  have hnd := hp.append (List.nodup_reverse.mpr hq) (fun _ ha hb =>
    disjoint_left.mp hd (hps (List.mem_toFinset.mpr ha)) (hq' (List.mem_toFinset.mpr hb)))
  refine ⟨l, hl.nodup_iff.mpr hnd, hc, ?_, ?_, hh.trans hph, by rw [ht, List.getLast?_reverse, hqh]⟩
  · rw [List.toFinset_eq_of_perm _ _ hl, List.toFinset_append]
    exact union_subset_union hps hq'
  · rw [hl.length_eq, List.length_append, List.length_reverse, hpl, hql]
    omega

end

lemma balanced_span {S C A B : Finset V} {u x y : V}
    (hs : S = insert u C) (hu : u ∉ C) (hd : Disjoint A B) (he : A ∪ B = C)
    (hab : A.card = B.card) (hx : x ∈ A) (hy : y ∈ B)
    (h₁ : ∀ a ∈ A, ∀ b ∈ B, D.Adj a b) (h₂ : ∀ b ∈ B, ∀ a ∈ A, D.Adj b a)
    (hux : D.Adj u x) (hyu : D.Adj y u) : Full D S := by
  intro k hk hle
  rw [hs, card_insert_of_notMem hu, ← he, card_union_of_disjoint hd, hab] at hle
  let r := k / 2
  have hr : 1 ≤ r := by unfold r; omega
  have ha : r ≤ A.card := by unfold r; omega
  have hb : r ≤ B.card := by unfold r; omega
  obtain ⟨p, hp, hch, hsub, hlen, hh, ht⟩ :=
    balanced_path hx hy hd hr ha hb h₁ h₂
  rw [he] at hsub
  have hps : p.toFinset ⊆ S := by rw [hs]; exact hsub.trans (subset_insert _ _)
  by_cases h : k = 2 * r
  · exact ⟨p, ⟨hp, hch, x, y, hh, ht, h₂ y hy x hx⟩, hps, hlen.trans h.symm⟩
  have hne : p ≠ [] := by rintro rfl; simp at hh
  have hu' : u ∉ p := fun hm => hu (hsub (List.mem_toFinset.mpr hm))
  refine ⟨u :: p, ⟨List.nodup_cons.mpr ⟨hu', hp⟩, hch.cons (by simpa [hh] using hux),
    u, y, rfl, by rw [List.getLast?_cons_of_ne_nil hne, ht], hyu⟩, ?_, ?_⟩
  · rw [List.toFinset_cons]
    exact insert_subset (by rw [hs]; simp) hps
  · rw [List.length_cons, hlen]
    unfold r at h ⊢
    omega

lemma balanced_facts {C A : Finset V}
    (ha : A ⊆ C) (he : 2 * A.card = C.card)
    (h : ∀ x ∈ C, ∀ y ∈ C, D.Adj x y ↔ (x ∈ A ↔ y ∉ A)) :
    ∀ x ∈ C, (C.filter (D.Adj x)).card = A.card ∧
      (C.filter (fun y => D.Adj y x)) = C.filter (D.Adj x) := by
  intro x hx
  constructor
  · by_cases hxa : x ∈ A
    · have he' : C.filter (D.Adj x) = C \ A := by
        ext y
        rw [mem_filter, mem_sdiff]
        exact and_congr_right (fun hy => (h x hx y hy).trans (by simp [hxa]))
      rw [he', card_sdiff_of_subset ha]
      omega
    · have he' : C.filter (D.Adj x) = A := by
        ext y
        rw [mem_filter]
        constructor
        · rintro ⟨hy, e⟩
          exact Classical.byContradiction (fun hn => hxa (((h x hx y hy).mp e).mpr hn))
        · intro hy
          exact ⟨ha hy, (h x hx y (ha hy)).mpr (iff_of_false hxa (not_not.mpr hy))⟩
      rw [he']
  · ext y
    rw [mem_filter, mem_filter]
    exact and_congr_right (fun hy => (h y hy x hx).trans (by
      rw [h x hx y hy]
      tauto))

lemma balanced_degree {S C A : Finset V} {u : V}
    (hD : Good D S) (hs : S = insert u C) (hu : u ∉ C)
    (ha : A ⊆ C) (hn : 4 ≤ C.card) (he : 2 * A.card = C.card)
    (h : ∀ x ∈ C, ∀ y ∈ C, D.Adj x y ↔ (x ∈ A ↔ y ∉ A)) :
    ∀ x ∈ C, D.Adj u x ∨ D.Adj x u := by
  intro x hx
  obtain ⟨hcard, hsymm⟩ := balanced_facts ha he h x hx
  have hsub : C ⊆ S := by rw [hs]; exact subset_insert _ _
  have hbig := card_filter_add_card_filter_not (s := C) (D.Adj x)
  obtain ⟨y, hy, hyx⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < (C.filter (fun z => ¬ D.Adj x z)).card by
      rw [card_singleton]
      omega)
  have hne : x ≠ y := fun e => hyx (mem_singleton.mpr e.symm)
  obtain ⟨hyC, hxy⟩ := mem_filter.mp hy
  have hyx' : ¬ D.Adj y x := fun e => hxy (mem_filter.mp
    (hsymm ▸ mem_filter.mpr ⟨hyC, e⟩)).2
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (C.filter (D.Adj x)).card by omega)
  obtain ⟨hzC, hxz⟩ := mem_filter.mp hz
  have hyz : D.Adj y z := by
    rw [h x hx y hyC] at hxy
    rw [h x hx z hzC] at hxz
    rw [h y hyC z hzC]
    tauto
  have hd := hD.heavy x (hsub hx) ⟨y, hsub hyC, hne, hxy, hyx', z, hsub hzC, .inr ⟨hxz, hyz⟩⟩
  rw [remove_degree hu hs, degOn, hsymm, hcard, hs, card_insert_of_notMem hu] at hd
  by_contra e
  rw [not_or] at e
  rw [if_neg e.1, if_neg e.2] at hd
  omega

lemma across_parts {S C A : Finset V} {u : V}
    (hD : Good D S) (hs : S = insert u C) (hu : u ∉ C)
    (ha : A ⊆ C) (hn : 4 ≤ C.card) (he : 2 * A.card = C.card)
    (h : ∀ x ∈ C, ∀ y ∈ C, D.Adj x y ↔ (x ∈ A ↔ y ∉ A)) :
    ∃ x ∈ C, ∃ y ∈ C, D.Adj u x ∧ D.Adj y u ∧ (x ∈ A ↔ y ∉ A) := by
  have hsub : C ⊆ S := by rw [hs]; exact subset_insert _ _
  have huS : u ∈ S := by rw [hs]; simp
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < C.card by omega)
  have hne : u ≠ z := fun e => hu (e.symm ▸ hz)
  obtain ⟨x, hx, hux⟩ := on_first (hD.strong u huS z (hsub hz)) hne
  obtain ⟨y, hy, hyu⟩ := on_last (hD.strong z (hsub hz) u huS) hne.symm
  rw [hs] at hx hy
  have hx' := (mem_insert.mp hx).resolve_left (fun e => hD.loopless u (e ▸ hux))
  have hy' := (mem_insert.mp hy).resolve_left (fun e => hD.loopless u (e ▸ hyu))
  by_cases hxy : x ∈ A ↔ y ∉ A
  · exact ⟨x, hx', y, hy', hux, hyu, hxy⟩
  have hcard := (balanced_facts ha he h x hx').1
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C.filter (D.Adj x)).card by omega)
  obtain ⟨hwC, hxw⟩ := mem_filter.mp hw
  have hdiff := (h x hx' w hwC).mp hxw
  rcases balanced_degree hD hs hu ha hn he h w hwC with huw | hwu
  · exact ⟨w, hwC, y, hy', huw, hyu, by tauto⟩
  · exact ⟨x, hx', w, hwC, hux, hwu, hdiff⟩

lemma balanced_lift {S C : Finset V} {u : V}
    (hD : Good D S) (hs : S = insert u C) (hu : u ∉ C)
    (hc : Balanced D C) : Full D S := by
  obtain ⟨hn, A, ha, he, h⟩ := hc
  obtain ⟨x, hx, y, hy, hux, hyu, hxy⟩ := across_parts hD hs hu ha hn he h
  let L := C.filter (D.Adj y)
  let R := C.filter (D.Adj x)
  have hL : ∀ w, w ∈ L ↔ w ∈ C ∧ (y ∈ A ↔ w ∉ A) := by
    intro w
    rw [mem_filter]
    exact and_congr_right (fun hw => h y hy w hw)
  have hR : ∀ w, w ∈ R ↔ w ∈ C ∧ (x ∈ A ↔ w ∉ A) := by
    intro w
    rw [mem_filter]
    exact and_congr_right (fun hw => h x hx w hw)
  have hl : L.card = R.card := ((balanced_facts ha he h y hy).1).trans
    (balanced_facts ha he h x hx).1.symm
  have hd : Disjoint L R := by
    rw [disjoint_left]
    intro a h₁ h₂
    rw [hL] at h₁
    rw [hR] at h₂
    tauto
  have hB : L ∪ R = C := by
    ext w
    rw [mem_union, hL, hR]
    tauto
  refine balanced_span hs hu hd hB hl ((hL x).mpr ⟨hx, by tauto⟩)
    ((hR y).mpr ⟨hy, hxy⟩) ?_ ?_ hux hyu
  · intro a h₁ b h₂
    rw [hL] at h₁
    rw [hR] at h₂
    rw [h a h₁.1 b h₂.1]
    tauto
  · intro b h₂ a h₁
    rw [hL] at h₁
    rw [hR] at h₂
    rw [h b h₂.1 a h₁.1]
    tauto

lemma reduce_one {S C : Finset V} {u : V}
    (hD : Good D S) (hC : CircuitOn D C) (hs : S = insert u C) (hu : u ∉ C)
    (hn : 3 ≤ C.card) (h : Good D C → Full D C ∨ LocalOn D C ∨ Balanced D C) :
    Full D S ∨ LocalOn D S := by
  by_cases hfull : Full D S
  · exact .inl hfull
  have hl : degOn D S u < S.card := by
    by_contra hn'
    exact hfull (heavy_full hD hC hu hs (le_of_not_gt hn'))
  rcases h (delete_light hD hC hs hu hl hfull) with h | h | h
  · exact .inl (lift_full hD hC hs hu hn h)
  · exact .inr (lift_local hD hs hu hl h)
  · exact .inl (balanced_lift hD hs hu h)

lemma classify {S : Finset V} (hD : Good D S) (hn : 3 ≤ S.card) :
    Full D S ∨ LocalOn D S ∨ Balanced D S := by
  induction S using (measure (fun T : Finset V => T.card)).wf.induction with
  | h S ih =>
    by_cases hsmall : S.card = 3
    · left
      intro k hk hle
      obtain ⟨c, hc, he⟩ := hamilton hD (by omega)
      have hlen := congrArg Finset.card he
      rw [List.card_toFinset, List.dedup_eq_self.mpr hc.1] at hlen
      exact ⟨c, hc, he.subset, by omega⟩
    rcases near_hamilton hD (by omega) with ⟨c, hc, hs, hl⟩ | he
    · have hcard : c.toFinset.card = c.length := by
        rw [List.card_toFinset, List.dedup_eq_self.mpr hc.1]
      obtain ⟨u, hu⟩ := card_eq_one.mp
        (show (S \ c.toFinset).card = 1 by rw [card_sdiff_of_subset hs]; omega)
      have hum : u ∈ S \ c.toFinset := by rw [hu]; simp
      have he : S = insert u c.toFinset := by
        rw [← union_sdiff_of_subset hs, hu]
        ext x
        simp
      rcases reduce_one hD ⟨c, hc, rfl⟩ he (mem_sdiff.mp hum).2 (by omega)
        (fun h => ih c.toFinset (by change c.toFinset.card < S.card; omega) h (by omega)) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr he

end

variable {D : Digraph V} [DecidableRel D.Adj]

lemma good_all (h0 : ∀ v, ¬ D.Adj v v) (hs : Strong D)
    (hd : ∀ u, InPair D u → Fintype.card V ≤ degree D u) : Good D univ := by
  refine ⟨h0, ?_, ?_⟩
  · intro x _ y _
    obtain ⟨p, hh, ht, hp, hch⟩ := hs x y
    exact ⟨p, hh, ht, hp, hch, subset_univ _⟩
  · intro x _ hp
    obtain ⟨y, _, hne, hxy, hyx, z, _, he⟩ := hp
    rw [card_univ]
    exact hd x ⟨y, hne, hxy, hyx, z, he⟩

omit [DecidableRel D.Adj] in
lemma full_all (h : Full D univ) : Pancyclic D := by
  intro k hk hle
  obtain ⟨p, hp, _, hlen⟩ := h k hk (by rw [card_univ]; exact hle)
  exact hlen ▸ as_cycle hp

omit [DecidableRel D.Adj] [DecidableEq V] in
lemma local_all (h : LocalOn D univ) : LocallySemicomplete D := by
  intro z x y hne he
  by_contra hn
  rw [not_or] at hn
  exact h x (mem_univ _) ⟨y, mem_univ _, hne, hn.1, hn.2, z, mem_univ _, he⟩

omit [DecidableRel D.Adj] [DecidableEq V] in
lemma balanced_all (h : Balanced D univ) : InDB D := by
  obtain ⟨hn, A, _, he, hA⟩ := h
  rw [card_univ] at hn he
  exact ⟨hn, A, he, fun x y => hA x (mem_univ _) y (mem_univ _)⟩

omit [DecidableRel D.Adj] in
lemma no_triangle (h : InDB D) : ¬ Pancyclic D := by
  obtain ⟨hn, A, _, he⟩ := h
  intro hp
  obtain ⟨f, _, hf⟩ := hp 3 le_rfl (by omega)
  have h₁ : f 0 ∈ A ↔ f 1 ∉ A := (he _ _).mp (hf 0)
  have h₂ : f 1 ∈ A ↔ f 2 ∉ A := (he _ _).mp (hf 1)
  have h₃ : f 2 ∈ A ↔ f 0 ∉ A := (he _ _).mp (hf 2)
  tauto

lemma result (hn : 3 ≤ Fintype.card V) (h0 : ∀ v, ¬ D.Adj v v) (hs : Strong D)
    (hd : ∀ u, InPair D u → Fintype.card V ≤ degree D u) :
    Pancyclic D ↔ ¬ InDL D ∧ ¬ InDB D := by
  constructor
  · intro hp
    exact ⟨fun h => h.2 hp, fun h => no_triangle h hp⟩
  · rintro ⟨hl, hb⟩
    by_contra hn'
    rcases classify (good_all h0 hs hd) (by rw [card_univ]; exact hn) with hp | hp | hp
    · exact hn' (full_all hp)
    · exact hl ⟨local_all hp, hn'⟩
    · exact hb (balanced_all hp)

end OMA.S_arxiv_2504_21628_c2

open OMA.S_arxiv_2504_21628_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_21628_c2.main := by
  intro V _ _ D _ hn h0 hs hd
  exact result hn h0 hs hd
