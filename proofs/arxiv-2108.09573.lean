import OMAStatements.S_arxiv_2108_09573
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Acyclic

-- Problem: Metric dimensions vs. cyclomatic number of graphs with minimum degree at least two
-- Upstream: formal-conjectures statements/arxiv-2108.09573.lean:0 (declaration OMA.S_arxiv_2108_09573.main)
-- Credit: OpenAI

open SimpleGraph OMA.S_arxiv_2108_09573

namespace OMA.MetricLayers

variable {V : Type} {G : SimpleGraph V}

def down (G : SimpleGraph V) (r x y : V) : Prop := G.dist r x = G.dist r y + G.dist x y

def below (G : SimpleGraph V) (r x y : V) : Prop := G.Adj x y ∧ G.dist r x = G.dist r y + 1

def horizontal (G : SimpleGraph V) (r x y : V) : Prop := G.Adj x y ∧ G.dist r x = G.dist r y

def peak (G : SimpleGraph V) (r s : V) : Prop := ∀ t, G.Adj s t → G.dist r t ≤ G.dist r s

def side (G : SimpleGraph V) (r : V) (S : Finset V) (a b : V) : Prop :=
  a ∈ S ∧ (∀ c, c ≠ b → horizontal G r a c → c ∈ S) ∧
    (∀ c, below G r c a → ∃ s ∈ S, down G r s c)

def plan (G : SimpleGraph V) (r q : V) (S : Finset V) : Prop :=
  r ∈ S ∧ (∀ x, peak G r x → x ∈ S ∨ x = q) ∧
  (∀ x a b, below G r x a → below G r x b → a ≠ b → a ∈ S ∨ b ∈ S) ∧
  (∀ a b, horizontal G r a b → (a ∈ S ∧ b ∈ S) ∨ side G r S a b ∨ side G r S b a)

lemma down_refl (r x : V) : down G r x x := by simp [down]

lemma down_trans (hc : G.Connected) {r x y z : V}
    (hxy : down G r x y) (hyz : down G r y z) : down G r x z := by
  unfold down at *
  have ha := hc.dist_triangle (u := x) (v := y) (w := z)
  have hb := hc.dist_triangle (u := r) (v := z) (w := x)
  rw [dist_comm (u := z) (v := x)] at hb
  omega

lemma down_step (hc : G.Connected) {r x y : V} (hxy : x ≠ y)
    (h : down G r x y) : ∃ z, below G r x z ∧ down G r z y := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons x z y hxz p =>
    have h₁ := G.dist_le p
    have h₂ := hc.dist_triangle (u := r) (v := z) (w := x)
    have h₃ := hc.dist_triangle (u := r) (v := y) (w := z)
    rw [dist_eq_one_iff_adj.mpr hxz.symm] at h₂
    rw [dist_comm (u := y) (v := z)] at h₃
    simp only [Walk.length_cons] at hp
    unfold down at *
    exact ⟨z, ⟨hxz, by omega⟩, by omega⟩

lemma below_exists (hc : G.Connected) {r x : V} (hx : x ≠ r) : ∃ y, below G r x y := by
  have hh : down G r x r := by simp [down, dist_comm (u := x) (v := r)]
  obtain ⟨y,hh',_⟩ := down_step hc hx hh
  exact ⟨y,hh'⟩

lemma adj_class (hc : G.Connected) {r x y : V} (h : G.Adj x y) :
    below G r x y ∨ horizontal G r x y ∨ below G r y x := by
  have h₁ := hc.dist_triangle (u := r) (v := x) (w := y)
  have h₂ := hc.dist_triangle (u := r) (v := y) (w := x)
  rw [dist_eq_one_iff_adj.mpr h] at h₁
  rw [dist_eq_one_iff_adj.mpr h.symm] at h₂
  by_cases e : G.dist r x = G.dist r y
  · exact Or.inr (Or.inl ⟨h,e⟩)
  by_cases hl : G.dist r x < G.dist r y
  · exact Or.inr (Or.inr ⟨h.symm,by omega⟩)
  · exact Or.inl ⟨h,by omega⟩

lemma down_max [Fintype V] (hc : G.Connected) (r x : V) :
    ∃ s, down G r s x ∧ peak G r s := by
  classical
  let A := Finset.univ.filter fun t => down G r t x
  have hx : x ∈ A := by simp [A, down_refl]
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image A (fun t => G.dist r t) ⟨x, hx⟩
  have hsx : down G r s x := (Finset.mem_filter.mp hs).2
  refine ⟨s, hsx, fun t ht => ?_⟩
  by_contra! hst
  have hts : down G r t s := by
    have h := hc.dist_triangle (u := r) (v := s) (w := t)
    rw [dist_eq_one_iff_adj.mpr ht] at h
    unfold down
    rw [dist_eq_one_iff_adj.mpr ht.symm]
    omega
  have hta : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ t, down_trans hc hts hsx⟩
  exact (not_lt_of_ge (hmax t hta)) hst

lemma down_unique {r : V}
    (hun : ∀ u a b, ¬peak G r u → below G r u a → below G r u b → a = b)
    (hc : G.Connected) {u x y : V} (hn : ¬peak G r u)
    (hx : down G r u x) (hy : down G r u y) (he : G.dist r x = G.dist r y) : x = y := by
  have aux (n : ℕ) : ∀ u x y : V, G.dist r u = n → ¬peak G r u →
      down G r u x → down G r u y → G.dist r x = G.dist r y → x = y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u x y hd hn hx hy he
      by_cases hux : u = x
      · subst x
        unfold down at hy
        exact hc.dist_eq_zero_iff.mp (by omega)
      by_cases huy : u = y
      · subst y
        unfold down at hx
        exact (hc.dist_eq_zero_iff.mp (by omega : G.dist u x = 0)).symm
      obtain ⟨a,ha,hax⟩ := down_step hc hux hx
      obtain ⟨b,hb,hby⟩ := down_step hc huy hy
      have hab := hun u a b hn ha hb
      subst b
      have hla := ha.2
      exact ih (G.dist r a) (by omega) a x y rfl (fun h => by have h' := h u ha.1.symm; omega) hax hby he
  exact aux _ u x y rfl hn hx hy he

lemma peak_neighbor [Fintype V] {r x : V} (hp : peak G r x) (hd : 2 ≤ (G.neighborSet x).ncard) :
    x ≠ r ∧ ∀ a, ∃ y, G.Adj x y ∧ y ≠ a := by
  classical
  have h₂ : 2 ≤ Fintype.card ↑(G.neighborSet x) := by
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hd
  have hh : ∀ a, ∃ y, G.Adj x y ∧ y ≠ a := by
    intro a
    by_cases ha : G.Adj x a
    · have h₃ : 1 < Fintype.card ↑(G.neighborSet x) := h₂
      obtain ⟨b,hb⟩ := Fintype.exists_ne_of_one_lt_card (α := ↑(G.neighborSet x)) h₃ ⟨a,ha⟩
      exact ⟨b,b.property,fun he => hb (Subtype.ext he)⟩
    · obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ↑(G.neighborSet x) by omega)
      exact ⟨b,b.property,fun he => ha (he ▸ b.property)⟩
  refine ⟨fun hr => ?_,hh⟩
  obtain ⟨y, hy, _⟩ := hh r
  subst x
  have hh' := hp y hy
  rw [SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr hy] at hh'
  omega

lemma down_separate [Fintype V] (hc : G.Connected) {r q : V} {S : Finset V}
    (hmax : ∀ s, peak G r s → s ∈ S ∨ s = q)
    (hfork : ∀ s a b, below G r s a → below G r s b → a ≠ b → a ∈ S ∨ b ∈ S)
    {x y : V} (hxy : x ≠ y) (hlevel : G.dist r x = G.dist r y) :
    ∃ s ∈ S, ¬(down G r s x ↔ down G r s y) := by
  classical
  by_contra! h
  obtain ⟨w, hwx, hw⟩ := down_max hc r x
  obtain ⟨z, hzy, hz⟩ := down_max hc r y
  have existsCommon : ∃ w, down G r w x ∧ down G r w y := by
    rcases hmax w hw with hm | hwq
    · exact ⟨w, hwx, (h w hm).mp hwx⟩
    rcases hmax z hz with hm | hzq
    · exact ⟨z, (h z hm).mpr hzy, hzy⟩
    exact ⟨q, hwq ▸ hwx, hzq ▸ hzy⟩
  obtain ⟨w, hwx, hwy⟩ := existsCommon
  let A := Finset.univ.filter fun z => down G r z x ∧ down G r z y
  have hwA : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, hwy⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image A (fun z => G.dist r z) ⟨w, hwA⟩
  obtain ⟨hsx, hsy⟩ := (Finset.mem_filter.mp hs).2
  have hsx' : s ≠ x := by
    intro he
    subst s
    apply hxy
    apply (hc.dist_eq_zero_iff).mp
    unfold down at hsy
    omega
  have hsy' : s ≠ y := by
    intro he
    subst s
    apply hxy.symm
    apply (hc.dist_eq_zero_iff).mp
    unfold down at hsx
    omega
  obtain ⟨a, ha, hax⟩ := down_step hc hsx' hsx
  obtain ⟨b, hb, hby⟩ := down_step hc hsy' hsy
  have haA : a ∉ A := fun hm => by have hh := hmin a hm; have := ha.2; omega
  have hbA : b ∉ A := fun hm => by have hh := hmin b hm; have := hb.2; omega
  have hab : a ≠ b := by
    intro he
    subst b
    exact haA (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hax, hby⟩)
  rcases hfork s a b ha hb hab with haS | hbS
  · exact haA (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hax, (h a haS).mp hax⟩)
  · exact hbA (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (h b hbS).mpr hby, hby⟩)

lemma side_resolve (hc : G.Connected) {r : V} {S : Finset V} (hr : r ∈ S)
    {a b c d : V} (hab : horizontal G r a b) (hcd : G.Adj c d)
    (hs : side G r S a b) (hne : s(a,b) ≠ s(c,d)) :
    ∃ v ∈ S, min (G.dist v a) (G.dist v b) ≠ min (G.dist v c) (G.dist v d) := by
  have share (x : V) (hax : G.Adj a x) (hx : x ≠ b) :
      ∃ v ∈ S, min (G.dist v a) (G.dist v b) ≠ min (G.dist v a) (G.dist v x) := by
    rcases adj_class (r := r) hc hax with h | h | h
    · exact ⟨r,hr, by have := hab.2; have := h.2; omega⟩
    · exact ⟨x,hs.2.1 _ hx h, by
        simpa using (lt_min (hc.pos_dist_of_ne hax.ne.symm) (hc.pos_dist_of_ne hx)).ne'⟩
    · obtain ⟨s, hsm, hd⟩ := hs.2.2 _ h
      refine ⟨s, hsm, ?_⟩
      have ha := hc.dist_triangle (u := r) (v := a) (w := s)
      have hb := hc.dist_triangle (u := r) (v := b) (w := s)
      rw [dist_comm (u := a) (v := s)] at ha
      rw [dist_comm (u := b) (v := s)] at hb
      have hh := h.2
      have hh' := hab.2
      unfold down at hd
      omega
  by_cases hac : a = c
  · subst c
    exact share d hcd (fun he => hne (by rw [he]))
  by_cases had : a = d
  · subst d
    obtain ⟨s, hsm, hsn⟩ := share c hcd.symm (fun he => hne (by rw [he]; exact Sym2.eq_swap))
    exact ⟨s,hsm,by simpa only [min_comm (G.dist s a) (G.dist s c)] using hsn⟩
  exact ⟨a,hs.1,by simpa using (lt_min (hc.pos_dist_of_ne hac) (hc.pos_dist_of_ne had)).ne⟩

lemma marked_resolve (hc : G.Connected) {S : Finset V} {a b c d : V}
    (hs : a ∈ S) (ht : b ∈ S) (hab : G.Adj a b) (hne : s(a,b) ≠ s(c,d)) :
    ∃ v ∈ S, min (G.dist v a) (G.dist v b) ≠ min (G.dist v c) (G.dist v d) := by
  by_cases hac : a = c
  · subst c
    have hbd : b ≠ d := by rintro rfl; exact hne rfl
    exact ⟨b,ht,by simpa using (lt_min (hc.pos_dist_of_ne hab.ne.symm) (hc.pos_dist_of_ne hbd)).ne⟩
  by_cases had : a = d
  · subst d
    have hbc : b ≠ c := by rintro rfl; exact hne Sym2.eq_swap
    exact ⟨b,ht,by simpa using (lt_min (hc.pos_dist_of_ne hbc) (hc.pos_dist_of_ne hab.ne.symm)).ne⟩
  exact ⟨a,hs,by simpa using (lt_min (hc.pos_dist_of_ne hac) (hc.pos_dist_of_ne had)).ne⟩

lemma lower (hc : G.Connected) {r s a b : V} (h : G.dist r a < G.dist r b) :
    (G.dist r s = G.dist r b + min (G.dist s a) (G.dist s b)) ↔ down G r s b := by
  have ha := hc.dist_triangle (u := r) (v := a) (w := s)
  have hb := hc.dist_triangle (u := r) (v := b) (w := s)
  rw [dist_comm (u := a) (v := s)] at ha
  rw [dist_comm (u := b) (v := s)] at hb
  unfold down
  omega

lemma plan_generates [Fintype V] (hc : G.Connected) {r q : V} {S : Finset V}
    (hplan : plan G r q S) : IsVertexGenerator G S ∧ IsEdgeGenerator G S := by
  obtain ⟨hr,hmax,hfork,hhor⟩ := hplan
  have resolveH (a b c d : V) (hab : horizontal G r a b) (hcd : G.Adj c d)
      (hne : s(a,b) ≠ s(c,d)) :
      ∃ v ∈ S, min (G.dist v a) (G.dist v b) ≠ min (G.dist v c) (G.dist v d) := by
    rcases hhor a b hab with ⟨ha,hb⟩ | ha | hb
    · exact marked_resolve hc ha hb hab.1 hne
    · exact side_resolve hc hr hab hcd ha hne
    · obtain ⟨s,hs,h⟩ := side_resolve hc hr ⟨hab.1.symm,hab.2.symm⟩ hcd hb
        (fun he => hne (Sym2.eq_swap.trans he))
      exact ⟨s,hs,by simpa only [min_comm (G.dist s b) (G.dist s a)] using h⟩
  constructor
  · intro x y hxy
    by_cases hlevel : G.dist r x = G.dist r y
    · obtain ⟨s, hs, he⟩ := down_separate hc hmax hfork hxy hlevel
      exact ⟨s, hs, fun heq => he (by simp only [down, hlevel, heq])⟩
    · exact ⟨r, hr, hlevel⟩
  · have ordered (a b c d : V) (hab : G.Adj a b) (hcd : G.Adj c d)
        (hne : s(a,b) ≠ s(c,d)) (habL : G.dist r a ≤ G.dist r b)
        (hcdL : G.dist r c ≤ G.dist r d) :
        ∃ v ∈ S, min (G.dist v a) (G.dist v b) ≠ min (G.dist v c) (G.dist v d) := by
      by_cases habH : G.dist r a = G.dist r b
      · exact resolveH a b c d ⟨hab,habH⟩ hcd hne
      by_cases hcdH : G.dist r c = G.dist r d
      · obtain ⟨v,hv,hn⟩ := resolveH c d a b ⟨hcd,hcdH⟩ hab hne.symm
        exact ⟨v,hv,hn.symm⟩
      by_cases hl : G.dist r a = G.dist r c
      swap
      · exact ⟨r, hr, by simpa only [min_eq_left habL, min_eq_left hcdL] using hl⟩
      have hbl : below G r b a := by
        have hh := hc.dist_triangle (u := r) (v := a) (w := b)
        rw [dist_eq_one_iff_adj.mpr hab] at hh
        exact ⟨hab.symm, by omega⟩
      have hdl : below G r d c := by
        have hh := hc.dist_triangle (u := r) (v := c) (w := d)
        rw [dist_eq_one_iff_adj.mpr hcd] at hh
        exact ⟨hcd.symm, by omega⟩
      by_cases hbd : b = d
      · subst d
        have hac : a ≠ c := by rintro rfl; exact hne rfl
        rcases hfork b a c hbl hdl hac with ha | hcc
        · exact ⟨a,ha,by simpa using (lt_min (hc.pos_dist_of_ne hac) (hc.pos_dist_of_ne hab.ne)).ne⟩
        · exact ⟨c,hcc,by simpa using (lt_min (hc.pos_dist_of_ne hac.symm) (hc.pos_dist_of_ne hcd.ne)).ne'⟩
      have hEq : G.dist r b = G.dist r d := by have := hbl.2; have := hdl.2; omega
      obtain ⟨s, hs, hsep⟩ := down_separate hc hmax hfork hbd hEq
      refine ⟨s, hs, fun he => hsep ?_⟩
      rw [← lower hc (lt_of_le_of_ne habL habH), ← lower hc (lt_of_le_of_ne hcdL hcdH), he,hEq]
    intro a b c d hab hcd hne
    by_cases habL : G.dist r a ≤ G.dist r b
    · by_cases hcdL : G.dist r c ≤ G.dist r d
      · exact ordered a b c d hab hcd hne habL hcdL
      · obtain ⟨v, hv, h⟩ := ordered a b d c hab hcd.symm
          (fun he => hne (he.trans Sym2.eq_swap)) habL (le_of_not_ge hcdL)
        exact ⟨v, hv, by simpa only [min_comm (G.dist v d) (G.dist v c)] using h⟩
    · by_cases hcdL : G.dist r c ≤ G.dist r d
      · obtain ⟨v, hv, h⟩ := ordered b a c d hab.symm hcd
          (fun he => hne (Sym2.eq_swap.trans he)) (le_of_not_ge habL) hcdL
        exact ⟨v, hv, by simpa only [min_comm (G.dist v b) (G.dist v a)] using h⟩
      · obtain ⟨v, hv, h⟩ := ordered b a d c hab.symm hcd.symm
          (fun he => hne ((Sym2.eq_swap.trans he).trans Sym2.eq_swap))
          (le_of_not_ge habL) (le_of_not_ge hcdL)
        rw [min_comm (G.dist v b) (G.dist v a), min_comm (G.dist v d) (G.dist v c)] at h
        exact ⟨v,hv,h⟩

lemma getF [Fintype V] (r : V) (p : V → V)
    (hp : ∀ x, x ≠ r → below G r x (p x)) :
    ∃ F : Finset (Sym2 V), (F.card : ℤ) = cyclomatic G ∧
      (∀ x y, horizontal G r x y → s(x,y) ∈ F) ∧
      (∀ x y, below G r x y → (s(x,y) ∈ F ↔ y ≠ p x)) := by
  classical
  let U : Finset V := Finset.univ.erase r
  let T := U.image (fun x => s(x, p x))
  let F := G.edgeFinset \ T
  have hu (x : V) : x ∈ U ↔ x ≠ r := by simp [U]
  have ht : T ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset.mpr (hp x ((hu x).mp hx)).1
  refine ⟨F, ?_, ?_, ?_⟩
  · have htc : T.card = U.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, h'⟩
      · exact h
      · have hxl := (hp x ((hu x).mp hx)).2
        have hyl := (hp y ((hu y).mp hy)).2
        rw [h'] at hxl
        rw [← h] at hyl
        omega
    have hU : U.card + 1 = Fintype.card V := Finset.card_erase_add_one (Finset.mem_univ r)
    have hF : F.card + T.card = G.edgeFinset.card := Finset.card_sdiff_add_card_eq_card ht
    have he : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [G.edgeFinset_card, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    unfold cyclomatic
    omega
  · intro x y h
    refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr h.1, fun he => ?_⟩
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp he
    have hh := (hp w ((hu w).mp hw)).2
    have hl := h.2
    rcases Sym2.eq_iff.mp heq with ⟨eq, eq'⟩ | ⟨eq, eq'⟩ <;> rw [eq', eq] at hh <;> omega
  · intro x y h
    have hl := h.2
    have hx : x ≠ r := fun he => by rw [he, SimpleGraph.dist_self] at hl; omega
    refine ⟨fun he heq => ?_, fun hn => Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr h.1, ?_⟩⟩
    · rcases heq with rfl
      exact (Finset.mem_sdiff.mp he).2 (Finset.mem_image.mpr ⟨x,(hu x).mpr hx,rfl⟩)
    · intro he
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp he
      rcases Sym2.eq_iff.mp heq with ⟨rfl, eq⟩ | ⟨eq, eq'⟩
      · exact hn eq.symm
      · have hh := (hp w ((hu w).mp hw)).2
        rw [eq', eq] at hh
        omega

lemma F_card [DecidableEq V] (F : Finset (Sym2 V)) : (F.biUnion Sym2.toFinset).card ≤ 2 * F.card := by
  have ht (e : Sym2 V) : e.toFinset.card ≤ 2 := by
    induction e using Sym2.ind with
    | h x y =>
      have hsub : s(x,y).toFinset ⊆ ({x,y} : Finset V) := by intro z hz; simpa using hz
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le x {y}).trans (by simp))
  calc
    _ ≤ ∑ e ∈ F, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ F, 2 := Finset.sum_le_sum fun e _ => ht e
    _ = _ := by simp [mul_comm]

lemma F_card_strict [DecidableEq V] {F : Finset (Sym2 V)} {x y z : V}
    (hy : s(x,y) ∈ F) (hz : s(x,z) ∈ F) (hn : y ≠ z) :
    (F.biUnion Sym2.toFinset).card < 2 * F.card := by
  let e := s(x,y)
  let F' := F.erase e
  have hze : s(x,z) ∈ F' := Finset.mem_erase.mpr
    ⟨fun he => hn ((Sym2.congr_right.mp he).symm),hz⟩
  have hi : 1 ≤ (e.toFinset ∩ F'.biUnion Sym2.toFinset).card := by
    apply Finset.card_pos.mpr
    exact ⟨x,Finset.mem_inter.mpr ⟨by simp [e],Finset.mem_biUnion.mpr ⟨_,hze,by simp⟩⟩⟩
  have hh : F.biUnion Sym2.toFinset = e.toFinset ∪ F'.biUnion Sym2.toFinset := by
    rw [← Finset.insert_erase hy, Finset.biUnion_insert]
  have h₁ := Finset.card_union_add_card_inter e.toFinset (F'.biUnion Sym2.toFinset)
  have h₂ := F_card F'
  have h₃ : e.toFinset.card ≤ 2 := by simpa using F_card {e}
  have h₄ := Finset.card_erase_add_one hy
  change F'.card + 1 = F.card at h₄
  rw [hh]
  omega

lemma build_helper [Fintype V] [DecidableEq V] {r q : V} (hc : G.Connected) (p : V → V)
    (F : Finset (Sym2 V)) (hPeak : ∀ x, peak G r x → x ∈ F.biUnion Sym2.toFinset)
    (hhori : ∀ x y, horizontal G r x y → s(x,y) ∈ F)
    (hbelow : ∀ x y, below G r x y → (s(x,y) ∈ F ↔ y ≠ p x))
    (hq : peak G r q) (D : Finset V)
    (hDp : ∀ x ∈ D, ¬ peak G r x)
    (hDb : ∀ x y, below G r x y → y ≠ p x → y ∉ D)
    (hDh : ∀ x y, x ∈ D → horizontal G r x y → G.dist r x < G.dist r q)
    (hDs : ∀ x y, x ∈ D → horizontal G r x y →
      side G r (insert r (((F.biUnion Sym2.toFinset).erase q) \ D)) y x) :
    plan G r q (insert r (((F.biUnion Sym2.toFinset).erase q) \ D)) := by
  let B := F.biUnion Sym2.toFinset
  let S := insert r (B.erase q \ D)
  have hmem (x : V) (hB : x ∈ B) (hnq : x ≠ q) (hD : x ∉ D) : x ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hnq,hB⟩,hD⟩)
  have hends (a b : V) (he : s(a,b) ∈ F) : a ∈ B ∧ b ∈ B :=
    ⟨Finset.mem_biUnion.mpr ⟨_,he,by simp⟩, Finset.mem_biUnion.mpr ⟨_,he,by simp⟩⟩
  have hh (a b : V) (he : horizontal G r a b) : horizontal G r b a := ⟨he.1.symm,he.2.symm⟩
  have hQside (a : V) (ha : horizontal G r q a) : side G r S a q := by
    refine ⟨hmem a (hends q a (hhori q a ha)).2 ha.1.ne.symm ?_, ?_, ?_⟩
    · intro hd
      have hx := hDh a q hd (hh q a ha)
      have hl := ha.2
      omega
    · intro c hcq h
      apply hmem c (hends a c (hhori a c h)).2 hcq
      intro hd
      have h' := hDh c a hd (hh a c h)
      have h₁ := h.2
      have h₂ := ha.2
      omega
    · intro c hcb
      obtain ⟨s,hs,hsp⟩ := down_max hc r c
      have hsq : s ≠ q := by
        intro he
        subst s
        have hh := hcb.2
        have hh' := ha.2
        unfold down at hs
        omega
      exact ⟨s,hmem s (hPeak s hsp) hsq (fun hd => hDp s hd hsp),hs⟩
  refine ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
  · intro x hx
    by_cases he : x = q
    · exact Or.inr he
    · exact Or.inl (hmem x (hPeak x hx) he (fun hd => hDp x hd hx))
  · intro x a b ha hb hn
    have hm (a : V) (ha : below G r x a) (hn : a ≠ p x) : a ∈ S := by
      refine hmem a (hends x a ((hbelow x a ha).mpr hn)).2 ?_ (hDb x a ha hn)
      intro he
      subst a
      have hl := ha.2
      have hl' := hq x ha.1.symm
      omega
    by_cases he : a = p x
    · exact Or.inr (hm b hb (by intro hh; exact hn (he.trans hh.symm)))
    · exact Or.inl (hm a ha he)
  · intro a b hab
    by_cases haq : a = q
    · subst a
      exact Or.inr (Or.inr (hQside b hab))
    by_cases hbq : b = q
    · subst b
      exact Or.inr (Or.inl (hQside a (hh a q hab)))
    by_cases haD : a ∈ D
    · exact Or.inr (Or.inr (hDs a b haD hab))
    by_cases hbD : b ∈ D
    · exact Or.inr (Or.inl (hDs b a hbD (hh a b hab)))
    have he := hends a b (hhori a b hab)
    exact Or.inl ⟨hmem a he.1 haq haD,hmem b he.2 hbq hbD⟩

lemma sharp_core [Fintype V] [DecidableEq V] {r q v : V} (p : V → V) (F : Finset (Sym2 V))
    (hq : peak G r q) (hqv : down G r q v)
    (hqPar : q ≠ v → down G r (p q) v)
    (hnear : ∀ x, x ≠ r → below G r x (p x))
    (hc : G.Connected)
    (hd : ∀ x, 2 ≤ (G.neighborSet x).ncard) (hdv : 3 ≤ (G.neighborSet v).ncard)
    (hv : (∃ a b, a ≠ b ∧ below G r v a ∧ below G r v b) ∨ ∃ t, horizontal G r v t)
    (hhori : ∀ x y, horizontal G r x y → s(x,y) ∈ F)
    (hbelow : ∀ x y, below G r x y → (s(x,y) ∈ F ↔ y ≠ p x)) :
    ∃ S : Finset V, S.card + 1 ≤ 2 * F.card ∧ plan G r q S := by
  classical
  let B := F.biUnion Sym2.toFinset
  have hcap : B.card ≤ 2 * F.card := F_card F
  have hends (x y : V) (h : s(x,y) ∈ F) : x ∈ B ∧ y ∈ B :=
    ⟨Finset.mem_biUnion.mpr ⟨_,h,by simp⟩,Finset.mem_biUnion.mpr ⟨_,h,by simp⟩⟩
  have hAllPeak (x : V) (hx : peak G r x) (y : V) (hxy : G.Adj x y) (hn : y ≠ p x) :
      s(x,y) ∈ F := by
    rcases adj_class (r := r) hc hxy with h | h | h
    · exact (hbelow x y h).mpr hn
    · exact hhori x y h
    · have h₁ := hx y hxy
      have h₂ := h.2
      omega
  have hPeakB (x : V) (hx : peak G r x) : x ∈ B := by
    obtain ⟨y,hy,hn⟩ := (peak_neighbor hx (hd x)).2 (p x)
    exact (hends x y (hAllPeak x hx y hy hn)).1
  have hbuild := build_helper hc p F hPeakB hhori hbelow hq
  have hqB := hPeakB q hq
  have hBerase := Finset.card_erase_add_one hqB
  by_cases hm : ∀ x y z, s(x,y) ∈ F → s(x,z) ∈ F → y = z
  swap
  · push_neg at hm
    obtain ⟨x,y,z,hy,hz,hn⟩ := hm
    have ht : B.card < 2 * F.card := F_card_strict hy hz hn
    have hs := Finset.card_insert_le r (B.erase q)
    refine ⟨insert r (B.erase q), by omega, ?_⟩
    simpa using hbuild ∅ (by simp) (by simp) (by simp) (by simp)
  have aux (x y : V) (hxy : s(x,y) ∈ F) (hnp : ¬peak G r x)
      (hl : G.dist r y ≤ G.dist r x)
      (hside : ∀ t, horizontal G r x t → G.dist r x < G.dist r q ∧
        side G r (insert r ((B.erase q) \ {x})) t x) :
      ∃ S : Finset V, S.card + 1 ≤ 2 * F.card ∧ plan G r q S := by
    have hxq : x ≠ q := fun he => hnp (he.symm ▸ hq)
    have hxB := (hends x y hxy).1
    have hxBq := Finset.mem_erase.mpr ⟨hxq,hxB⟩
    have hc₂ := Finset.card_erase_add_one hxBq
    have hc₃ : (insert r ((B.erase q) \ {x})).card ≤ ((B.erase q).erase x).card + 1 := by
      simpa only [Finset.sdiff_singleton_eq_erase] using
        Finset.card_insert_le r ((B.erase q).erase x)
    refine ⟨insert r ((B.erase q) \ {x}), by omega, hbuild {x} ?_ ?_ ?_ ?_⟩
    · intro z hz
      have he := Finset.mem_singleton.mp hz
      subst z
      exact hnp
    · intro z w hz hw hn
      have he := Finset.mem_singleton.mp hn
      subst w
      have h := hm x y z hxy (Sym2.eq_swap ▸ (hbelow z x hz).mpr hw)
      have h' := hz.2
      rw [h] at hl
      omega
    · intro z t hz ht
      have he := Finset.mem_singleton.mp hz
      subst z
      exact (hside t ht).1
    · intro z t hz ht
      have he := Finset.mem_singleton.mp hz
      subst z
      exact (hside t ht).2
  by_cases hFork : ∃ x a b, ¬peak G r x ∧ a ≠ b ∧ below G r x a ∧ below G r x b
  · obtain ⟨x,a,b,hx,hab,ha,hb⟩ := hFork
    have he : ∃ y, below G r x y ∧ y ≠ p x := by
      by_cases h : a = p x
      · exact ⟨b,hb,fun hb => hab (h.trans hb.symm)⟩
      · exact ⟨a,ha,h⟩
    obtain ⟨y,hy,hn⟩ := he
    have hxy := (hbelow x y hy).mpr hn
    refine aux x y hxy hx (by have := hy.2; omega) ?_
    intro t ht
    have h := hm x y t hxy (hhori x t ht)
    subst t
    have h₁ := hy.2
    have h₂ := ht.2
    omega
  have hvp : ¬peak G r v := by
    intro h
    obtain ⟨x,hx,hxn⟩ := (peak_neighbor h (hd v)).2 (p v)
    have hxF := hAllPeak v h x hx hxn
    have hsub : G.neighborSet v ⊆ ({p v,x} : Set V) := by
      intro y hy
      by_cases hpv : y = p v
      · simp [hpv]
      · have he := hm v x y hxF (hAllPeak v h y hy hpv)
        simp [← he]
    have hl := Set.ncard_le_ncard hsub
    have ht : ({p v,x} : Set V).ncard ≤ 2 := by simp [hxn.symm]
    omega
  have hu (x a b : V) (hn : ¬peak G r x) (ha : below G r x a) (hb : below G r x b) : a = b := by
    by_contra h
    exact hFork ⟨x,a,b,hn,h,ha,hb⟩
  obtain ⟨t, ht⟩ : ∃ t, horizontal G r v t := by
    rcases hv with ⟨a,b,hn,ha,hb⟩ | h
    · exact (hn (hu v a b hvp ha hb)).elim
    · exact h
  have hvq : v ≠ q := fun he => hvp (he.symm ▸ hq)
  have hvql : G.dist r v < G.dist r q := by
    have hh := hc.pos_dist_of_ne hvq.symm
    unfold down at hqv
    omega
  have hqp := hnear q (peak_neighbor hq (hd q)).1
  have hqf := hqPar hvq.symm
  have hvt := hhori v t ht
  refine aux v t hvt hvp ht.2.ge ?_
  intro w hw
  have he := hm v t w hvt (hhori v w hw)
  subst w
  let S := insert r ((B.erase q) \ {v})
  have hs (x : V) (hxB : x ∈ B) (hxq : x ≠ q) (hxv : x ≠ v) : x ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨hxq,hxB⟩, fun h => hxv (Finset.mem_singleton.mp h)⟩)
  have htt : G.dist r t = G.dist r v := ht.2.symm
  refine ⟨hvql, hs t (hends v t hvt).2 (by intro he; subst t; omega) ht.1.ne.symm, ?_, ?_⟩
  · intro c hcv hh
    exact (hcv ((hm t v c (Sym2.eq_swap ▸ hvt) (hhori t c hh)).symm)).elim
  · intro c hct
    have hcl := hct.2
    obtain ⟨s,hsc,hsp⟩ := down_max hc r c
    by_cases hsq : s = q
    · subst s
      have hqNot (w : V) (hwt : down G r w t) (hw : below G r q w) : w ≠ p q := by
        intro he
        subst w
        have hnot : ¬ peak G r (p q) := fun h => by
          have h' := h q hqp.1.symm
          have h'' := hqp.2
          omega
        exact ht.1.ne (down_unique hu hc hnot hqf hwt ht.2)
      by_cases hqc : q = c
      · subst c
        have hqt := (hbelow q t hct).mpr (hqNot t (down_refl r t) hct)
        have hh := hm t v q (Sym2.eq_swap ▸ hvt) (Sym2.eq_swap ▸ hqt)
        exact (hvq hh).elim
      · obtain ⟨z,hqz,hzc⟩ := down_step hc hqc hsc
        have hct' : down G r c t := by
          have hh := hct.2
          unfold down
          rw [dist_eq_one_iff_adj.mpr hct.1, hh]
        have hzt := down_trans hc hzc hct'
        have hzB := (hends q z ((hbelow q z hqz).mpr (hqNot z hzt hqz))).2
        refine ⟨z,hs z hzB hqz.1.ne.symm ?_,hzc⟩
        intro he
        subst z
        unfold down at hzc
        omega
    · refine ⟨s,hs s (hPeakB s hsp) hsq ?_,hsc⟩
      intro he
      subst s
      unfold down at hsc
      omega

lemma cycle_deg (n : ℕ) (h : 3 ≤ n) (x : Fin n) : (cycleGraph n).degree x = 2 := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k + 3 := ⟨n-3, by omega⟩
  exact cycleGraph_degree_three_le

lemma fin_surj {α β : Type} [Fintype α] [Fintype β] {f : α → β}
    (hi : Function.Injective f) (hl : Fintype.card β ≤ Fintype.card α) : Function.Surjective f := by
  classical
  by_contra hn
  exact (not_lt_of_ge hl) (Fintype.card_lt_of_injective_not_surjective f hi hn)

lemma cycle_vertex [Fintype V]
    (hc : G.Connected) (hd : ∀ v, 2 ≤ (G.neighborSet v).ncard)
    (hn : IsEmpty (G ≃g cycleGraph (Fintype.card V))) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ 3 ≤ (G.neighborSet v).ncard := by
  classical
  have hsum : 2 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc
      _ = ∑ _ : V, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v _ => by
        rw [← G.card_neighborSet_eq_degree]
        simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hd v
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have hex : ∃ u, ∃ p : G.Walk u u, p.IsCycle := by
    by_contra! h
    have ha : G.IsAcyclic := by intro u p; exact h u p
    have ht : G.IsTree := ⟨hc,ha⟩
    have hh := ht.card_edgeFinset
    omega
  obtain ⟨u,p,hp⟩ := hex
  by_contra! hall
  have heq (x : V) (hx : x ∈ p.support) : (G.neighborSet x).ncard ≤ 2 := by
    have hh := hall x (p.rotate x hx) (hp.rotate hx)
    omega
  have hclosed (x y : V) (hx : x ∈ p.support) (hxy : G.Adj x y) : y ∈ p.support := by
    have he : p.toSubgraph.neighborSet x = G.neighborSet x :=
      Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
        (by rw [hp.ncard_neighborSet_toSubgraph_eq_two hx]; exact heq x hx)
    have hy : y ∈ p.toSubgraph.neighborSet x := by rw [he]; exact hxy
    have hym := p.toSubgraph.neighborSet_subset_verts x hy
    simpa only [Walk.verts_toSubgraph, Set.mem_ofPred_eq] using hym
  have hwalk {x y : V} (q : G.Walk x y) (hx : x ∈ p.support) : y ∈ p.support := by
    induction q with
    | nil => exact hx
    | cons h q ih => exact ih (hclosed _ _ hx h)
  have hsp (x : V) : x ∈ p.support := hwalk (hc u x).some p.start_mem_support
  let f : Fin p.length → V := fun i => p.getVert i.val
  have hfi : Function.Injective f := fun i j h => Fin.ext
    (hp.getVert_injOn' (by exact Nat.le_pred_of_lt i.isLt) (by exact Nat.le_pred_of_lt j.isLt) h)
  have hfs : Function.Surjective f := by
    intro x
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp (hsp x)
    by_cases hh : i < p.length
    · exact ⟨⟨i,hh⟩, hi⟩
    · have hh' : i = p.length := by omega
      subst i
      exact ⟨⟨0, by have := hp.three_le_length; omega⟩, by simpa [f] using hi⟩
  have hN : p.length = Fintype.card V := by
    simpa using Fintype.card_congr (Equiv.ofBijective f ⟨hfi,hfs⟩)
  have hlen : 3 ≤ Fintype.card V := hN ▸ hp.three_le_length
  have hcopy : cycleGraph (Fintype.card V) ⊑ G := by
    apply (cycleGraph_isContained_iff (by omega)).mpr
    exact ⟨u,p,hp,hN⟩
  obtain ⟨g⟩ := hcopy
  have hgs : Function.Surjective g := fin_surj g.injective (by simp)
  have hgadj (x y : Fin (Fintype.card V)) (hxy : G.Adj (g x) (g y)) :
      (cycleGraph (Fintype.card V)).Adj x y := by
    have hi : Function.Injective (g.mapNeighborSet x) := (g.mapNeighborSet x).injective
    have hl : Fintype.card ↑(G.neighborSet (g x)) ≤
        Fintype.card ↑((cycleGraph (Fintype.card V)).neighborSet x) := by
      rw [G.card_neighborSet_eq_degree, (cycleGraph _).card_neighborSet_eq_degree, cycle_deg _ hlen]
      rw [← G.card_neighborSet_eq_degree]
      simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using heq (g x) (hsp (g x))
    have hsu := fin_surj hi hl
    obtain ⟨z,hz⟩ := hsu ⟨g y,hxy⟩
    have hh : (z : Fin (Fintype.card V)) = y := g.injective (congrArg Subtype.val hz)
    exact hh ▸ z.property
  let E : cycleGraph (Fintype.card V) ≃g G :=
    { toEquiv := Equiv.ofBijective g ⟨g.injective, hgs⟩
      map_rel_iff' := ⟨hgadj _ _, g.toHom.map_adj⟩ }
  exact hn.false E.symm

lemma avoid {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ ∃ w : G.Walk a b, v ∉ w.support := by
  let q := p.tail.reverse
  have hq : q.IsPath := hp.isPath_tail.reverse
  have hlen : 2 ≤ q.length := by
    dsimp [q]
    rw [Walk.length_reverse, Walk.length_tail]
    have := hp.three_le_length
    omega
  have hn : ¬q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have he : q.snd ≠ p.snd := by
    intro h
    have hh : q.getVert 1 = q.getVert q.length := h.trans q.getVert_length.symm
    have hh' := hq.getVert_injOn (show 1 ≤ q.length by omega) (show q.length ≤ q.length by rfl) hh
    omega
  refine ⟨q.snd,p.snd,he,q.adj_snd hn,p.adj_snd hp.not_nil,q.tail,?_⟩
  rw [q.support_tail_of_not_nil hn]
  have hnod := hq.support_nodup
  rw [← q.cons_tail_support] at hnod
  exact (List.nodup_cons.mp hnod).1

lemma find_root (hc : G.Connected) {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    ∃ r, (∃ a b, a ≠ b ∧ below G r v a ∧ below G r v b) ∨ ∃ t, horizontal G r v t := by
  classical
  by_contra! ho
  have haux (x : V) : ∃ y, x ≠ v → below G x v y := by
    by_cases hx : x = v
    · exact ⟨v,fun hh => (hh hx).elim⟩
    obtain ⟨y,hy⟩ := below_exists hc (Ne.symm hx)
    exact ⟨y,fun _ => hy⟩
  choose f hf using haux
  have hcolor {x y : V} (hx : x ≠ v) (hy : y ≠ v) (hxy : G.Adj x y) : f x = f y := by
    by_contra hh
    have hrx := hf x hx
    have hry := hf y hy
    have hnx : ¬below G y v (f x) := fun h => (ho y).1 (f x) (f y) hh h hry
    have hny : ¬below G x v (f y) := fun h => (ho x).1 (f x) (f y) hh hrx h
    have h₁ : below G y (f x) v := by
      rcases adj_class (r := y) hc hrx.1 with h | h | h
      · exact (hnx h).elim
      · exact ((ho y).2 (f x) h).elim
      · exact h
    have h₂ : below G x (f y) v := by
      rcases adj_class (r := x) hc hry.1 with h | h | h
      · exact (hny h).elim
      · exact ((ho x).2 (f y) h).elim
      · exact h
    have h₃ := hc.dist_triangle (u := x) (v := y) (w := f y)
    have h₄ := hc.dist_triangle (u := y) (v := x) (w := f x)
    rw [dist_eq_one_iff_adj.mpr hxy] at h₃
    rw [dist_eq_one_iff_adj.mpr hxy.symm] at h₄
    have e₁ := hrx.2
    have e₂ := hry.2
    have e₃ := h₁.2
    have e₄ := h₂.2
    omega
  have hf_id (a : V) (hva : G.Adj v a) : f a = a := by
    have hh := hf a hva.ne.symm
    have h₁ := hh.2
    rw [dist_eq_one_iff_adj.mpr hva.symm] at h₁
    exact ((hc.dist_eq_zero_iff).mp (by omega : G.dist a (f a) = 0)).symm
  have hwalk {x y : V} (w : G.Walk x y) (h : v ∉ w.support) : f x = f y := by
    induction w with
    | nil => rfl
    | @cons x z y hzx w ih =>
      have hn : v ∉ w.support := fun hm => h (by simp [hm])
      have hx : x ≠ v := fun he => h (by simp [← he])
      have hz : z ≠ v := fun he => hn (by simp [← he])
      exact (hcolor hx hz hzx).trans (ih hn)
  obtain ⟨a,b,hn,ha,hb,w,hw⟩ := avoid hp
  have h := hwalk w hw
  rw [hf_id a ha, hf_id b hb] at h
  exact hn h

end OMA.MetricLayers

open OMA.MetricLayers

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_09573.main := by
  classical
  intro V hV G hc hd hn
  obtain ⟨v,c,hc',hv⟩ := cycle_vertex hc hd hn
  obtain ⟨r,hr⟩ := find_root hc hc'
  obtain ⟨q,hqv,hq⟩ := down_max hc r v
  have hpar (x : V) : ∃ y, (x ≠ r → below G r x y) ∧ (x = q → q ≠ v → down G r y v) := by
    by_cases he : x = q ∧ q ≠ v
    · obtain ⟨rfl,hn⟩ := he
      obtain ⟨y,hy,hyv⟩ := down_step hc hn hqv
      exact ⟨y,fun _ => hy,fun _ _ => hyv⟩
    · have hsome : ∃ y, x ≠ r → below G r x y := by
        by_cases hx : x = r
        · exact ⟨r,fun hn => (hn hx).elim⟩
        obtain ⟨y,hy⟩ := below_exists hc hx
        exact ⟨y,fun _ => hy⟩
      obtain ⟨y,hy⟩ := hsome
      exact ⟨y,hy,fun h₁ h₂ => (he ⟨h₁,h₂⟩).elim⟩
  choose p hp using hpar
  have hp' (x : V) (hx : x ≠ r) := (hp x).1 hx
  obtain ⟨F,hFc,hFh,hFb⟩ := getF r p hp'
  obtain ⟨S,hS,hplan⟩ := sharp_core p F hq hqv ((hp q).2 rfl) hp' hc hd hv hr hFh hFb
  obtain ⟨hSV,hSE⟩ := plan_generates hc hplan
  have hvBound : dim G ≤ S.card := by
    unfold dim
    exact Nat.sInf_le ⟨S,rfl,hSV⟩
  have heBound : edim G ≤ S.card := by
    unfold edim
    exact Nat.sInf_le ⟨S,rfl,hSE⟩
  constructor <;> omega
