import OMAReductions.R_arxiv_2407_20217_R1

-- Credit: @longvvy

section

open OMA.S_arxiv_2407_20217
open Finset Relation
open scoped Classical

namespace ChainReliability

/-- A predicate agreeing at the ends of every available edge is constant. -/
private def Uniform {V I : Type} (F : I → V × V) (A : I → Prop) : Prop :=
  ∀ P : V → Prop, (∀ i, A i → (P (F i).1 ↔ P (F i).2)) → ∀ a b, P a ↔ P b

private theorem uniform_iff {V I : Type} (F : I → V × V) (A : I → Prop) :
    Uniform F A ↔
      ∀ a b, ReflTransGen (fun u v => ∃ i, A i ∧ Endpoints (F i) u v) a b := by
  refine ⟨fun h a b => (h (ReflTransGen _ a) ?_ a b).mp .refl, fun h P hp a b => ?_⟩
  · exact fun i hi => ⟨fun t => t.tail ⟨i, hi, Or.inl rfl⟩, fun t => t.tail ⟨i, hi, Or.inr rfl⟩⟩
  induction h a b with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨i, hi, e | e⟩ := step <;> have he := hp i hi <;> rw [e] at he
    exacts [ih.trans he, ih.trans he.symm]

private def Base (S : Finset PetersenEdge) : Prop :=
  ∀ a b, ReflTransGen (fun u v => ∃ i ∉ S, Endpoints (petersenEdge i) u v) a b

private theorem base_iff (S : Finset PetersenEdge) :
    Base S ↔ Uniform petersenEdge (· ∉ S) :=
  (uniform_iff _ _).symm

private theorem base_empty : Base ∅ := by
  rw [base_iff]
  intro P hp
  have outer (z : ZMod 5) : P (false, z) ↔ P (false, z + 1) :=
    hp (0, z) (notMem_empty _)
  have spoke (z : ZMod 5) : P (false, z) ↔ P (true, z) :=
    hp (2, z) (notMem_empty _)
  have reach (n : ℕ) : P (false, 0) ↔ P (false, (n : ZMod 5)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ih.trans (outer _)
  have allV (a : PetersenVertex) : P (false, 0) ↔ P a := by
    obtain ⟨b, z⟩ := a
    have hz := reach z.val
    rw [ZMod.natCast_zmod_val] at hz
    cases b
    · exact hz
    · exact hz.trans (spoke z)
  exact fun a b => (allV a).symm.trans (allV b)

/-- The surviving edges span a connected graph on ten vertices, so at least nine survive. -/
private theorem base_bound {S : Finset PetersenEdge} (h : Base S) : S.card < 7 := by
  let E := Sᶜ.image fun i => s((petersenEdge i).1, (petersenEdge i).2)
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 PetersenVertex))
  have c : G.Connected := ⟨fun a b => ((base_iff S).1 h (G.Reachable a) (fun i hi => by
    have r : G.Reachable (petersenEdge i).1 (petersenEdge i).2 := by
      obtain e | ne := eq_or_ne (petersenEdge i).1 (petersenEdge i).2
      · rw [e]
      exact SimpleGraph.Adj.reachable ⟨mem_image.2 ⟨i, mem_compl.2 hi, rfl⟩, ne⟩
    exact ⟨fun t => t.trans r, fun t => t.trans r.symm⟩) a b).1 .rfl⟩
  have := c.card_vert_le_card_edgeSet_add_one
  have : Nat.card G.edgeSet ≤ E.card :=
    (Nat.card_mono E.finite_toSet (by simp [G])).trans_eq (Nat.card_eq_finsetCard E)
  have : E.card ≤ Sᶜ.card := card_image_le
  simp [card_compl, ZMod.card] at *
  omega

variable {x : PetersenEdge → ℕ}

private def chain (x : PetersenEdge → ℕ) (i : NewEdge x) : RawVertex x × RawVertex x :=
  (chainVertex x i.1 i.2.val, chainVertex x i.1 (i.2.val + 1))

private def hit (D : Finset (NewEdge x)) : Finset PetersenEdge :=
  D.image Sigma.fst

private theorem mem_hit {D : Finset (NewEdge x)} {e : PetersenEdge} :
    e ∈ hit D ↔ ∃ j : Fin (x e), (⟨e, j⟩ : NewEdge x) ∈ D := by
  simp [hit, Sigma.exists]

private def Before (D : Finset (NewEdge x)) (e : PetersenEdge) (r : ℕ) : Prop :=
  ∃ j : Fin (x e), (⟨e, j⟩ : NewEdge x) ∈ D ∧ j.val < r

private def After (D : Finset (NewEdge x)) (e : PetersenEdge) (r : ℕ) : Prop :=
  ∃ j : Fin (x e), (⟨e, j⟩ : NewEdge x) ∈ D ∧ r ≤ j.val

/-- Give each end segment its endpoint's color, and color any segment
between two cuts true. -/
private def color (D : Finset (NewEdge x)) (P : PetersenVertex → Prop)
    (e : PetersenEdge) (r : ℕ) : Prop :=
  if Before D e r then After D e r ∨ P (petersenEdge e).2 else P (petersenEdge e).1

private def extend (D : Finset (NewEdge x)) (P : PetersenVertex → Prop) : RawVertex x → Prop :=
  Sum.elim P (fun i => color D P i.1 (i.2.val + 1))

private theorem color_step {D : Finset (NewEdge x)} (P : PetersenVertex → Prop)
    (e : PetersenEdge) (j : Fin (x e)) (hj : (⟨e, j⟩ : NewEdge x) ∉ D) :
    color D P e j.val ↔ color D P e (j.val + 1) := by
  have key (i : Fin (x e)) (hi : (⟨e, i⟩ : NewEdge x) ∈ D) :
      i.val < j.val ↔ i.val < j.val + 1 := by
    have : i.val ≠ j.val := fun h => hj (Fin.ext h ▸ hi)
    omega
  have left : Before D e j.val ↔ Before D e (j.val + 1) :=
    exists_congr fun i => and_congr_right (key i)
  have right : After D e j.val ↔ After D e (j.val + 1) :=
    exists_congr fun i => and_congr_right fun hi => by have := key i hi; omega
  simp only [color, left, right]

private theorem extend_pos {D : Finset (NewEdge x)} {P : PetersenVertex → Prop}
    (hp : ∀ e ∉ hit D, P (petersenEdge e).1 ↔ P (petersenEdge e).2)
    (e : PetersenEdge) (r : ℕ) (hr : r ≤ x e) :
    extend D P (chainVertex x e r) ↔ color D P e r := by
  cases r with
  | zero => simp [chainVertex, extend, color, Before]
  | succ r =>
    by_cases hint : r < x e - 1
    · simp [chainVertex, hint, extend]
    have hend : r + 1 = x e := by omega
    have no : ¬ After D e (r + 1) := by
      rintro ⟨i, _, hi⟩
      omega
    have eq : Before D e (r + 1) ↔ e ∈ hit D := by
      simp [Before, hend, mem_hit]
    by_cases he : e ∈ hit D
    · simp [chainVertex, hint, extend, color, no, eq, he]
    · simpa [chainVertex, hint, extend, color, no, eq, he] using (hp e he).symm

private theorem extend_agrees {D : Finset (NewEdge x)} {P : PetersenVertex → Prop}
    (hp : ∀ e ∉ hit D, P (petersenEdge e).1 ↔ P (petersenEdge e).2) :
    ∀ i ∉ D, extend D P (chain x i).1 ↔ extend D P (chain x i).2 := by
  rintro ⟨e, j⟩ hj
  exact (extend_pos hp e j.val j.isLt.le).trans
    ((color_step P e j hj).trans (extend_pos hp e (j.val + 1) j.isLt).symm)

private def Valid (D : Finset (NewEdge x)) : Prop :=
  Set.InjOn Sigma.fst (D : Set (NewEdge x)) ∧ Base (hit D)

private theorem necessary {D : Finset (NewEdge x)} (h : Uniform (chain x) (· ∉ D)) :
    Valid D := by
  refine ⟨?_, (base_iff _).2 fun P hp a b => h _ (extend_agrees hp) (.inl a) (.inl b)⟩
  rintro ⟨e, a⟩ ha ⟨_, b⟩ hb rfl
  have key (a b : Fin (x e)) (ha : (⟨e, a⟩ : NewEdge x) ∈ D)
      (hb : (⟨e, b⟩ : NewEdge x) ∈ D) : ¬ a < b := by
    intro lt
    have t : color D (fun _ => False) e (a.val + 1) := by
      rw [color, if_pos]
      exacts [.inl ⟨b, hb, lt⟩, ⟨a, ha, Nat.lt_succ_self _⟩]
    exact (h _ (extend_agrees (P := fun _ => False) fun _ _ => Iff.rfl) _ (.inl (false, 0))).mp
      ((extend_pos (fun _ _ => Iff.rfl) e _ a.isLt).mpr t)
  exact congrArg _ (le_antisymm (not_lt.1 (key b a hb ha)) (not_lt.1 (key a b ha hb)))

/-- A predicate is constant on any uninterrupted interval of a chain. -/
private theorem interval {D : Finset (NewEdge x)} {Q : RawVertex x → Prop}
    (hq : ∀ i ∉ D, Q (chain x i).1 ↔ Q (chain x i).2)
    (e : PetersenEdge) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ x e)
    (clear : ∀ j : Fin (x e), a ≤ j.val → j.val < b → (⟨e, j⟩ : NewEdge x) ∉ D) :
    Q (chainVertex x e a) ↔ Q (chainVertex x e b) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have prev := ih (by omega) (fun j lo hi => clear j lo (by omega))
    exact prev.trans (hq ⟨e, ⟨b, hb⟩⟩ (clear ⟨b, hb⟩ hab (Nat.lt_succ_self _)))

private theorem end_pos (pos : ∀ e, 0 < x e) (e : PetersenEdge) :
    chainVertex x e (x e) = .inl (petersenEdge e).2 := by
  simp [chainVertex, (pos e).ne']

private theorem sufficient (pos : ∀ e, 0 < x e) {D : Finset (NewEdge x)}
    (h : Valid D) : Uniform (chain x) (· ∉ D) := by
  intro Q hq
  have intact (e : PetersenEdge) (he : e ∉ hit D) :
      Q (.inl (petersenEdge e).1) ↔ Q (.inl (petersenEdge e).2) := by
    rw [← end_pos pos e]
    exact interval hq e 0 (x e) (Nat.zero_le _) le_rfl
      (fun j _ _ hj => he (mem_hit.mpr ⟨j, hj⟩))
  have base := (base_iff _).mp h.2 (fun v => Q (.inl v)) intact
  have attached (v : RawVertex x) : ∃ a : PetersenVertex, Q v ↔ Q (.inl a) := by
    rcases v with a | ⟨e, i⟩
    · exact ⟨a, Iff.rfl⟩
    have internal : chainVertex x e (i.val + 1) = .inr ⟨e, i⟩ := by
      simp [chainVertex, i.isLt]
    rw [← internal]
    by_cases left : Before D e (i.val + 1)
    · obtain ⟨j, hj, lt⟩ := left
      refine ⟨(petersenEdge e).2, ?_⟩
      rw [← end_pos pos e]
      refine interval hq e _ _ (by omega) le_rfl ?_
      intro k hk _ hd
      have eq : (⟨e, j⟩ : NewEdge x) = ⟨e, k⟩ := h.1 hj hd rfl
      cases eq
      omega
    · refine ⟨(petersenEdge e).1, ?_⟩
      exact (interval hq e 0 _ (Nat.zero_le _) (by omega)
        (fun j _ lt hj => left ⟨j, hj, lt⟩)).symm
  choose f hf using attached
  exact fun v w => (hf v).trans ((base _ _).trans (hf w).symm)

variable {n m : ℕ}

private def network (v : RawVertex x ≃ Fin n) (l : NewEdge x ≃ Fin m) : MultiGraph n m :=
  fun i => (v (chain x (l.symm i)).1, v (chain x (l.symm i)).2)

private def kept (l : NewEdge x ≃ Fin m) : Finset (NewEdge x) ≃ Finset (Fin m) :=
  l.finsetCongr.trans (compl_involutive.toPerm _)

private theorem kept_mem (l : NewEdge x ≃ Fin m) (D : Finset (NewEdge x)) (i : Fin m) :
    i ∈ kept l D ↔ l.symm i ∉ D := by
  simp [kept]

private theorem connected_iff (pos : ∀ e, 0 < x e)
    (v : RawVertex x ≃ Fin n) (l : NewEdge x ≃ Fin m) (D : Finset (NewEdge x)) :
    ConnectedWith (network v l) (kept l D) ↔ Valid D := by
  rw [ConnectedWith, ← uniform_iff]
  refine ⟨fun h => necessary fun Q hq a b => ?_, fun h P hp a b => ?_⟩
  · simpa using h (Q ∘ v.symm)
      (fun i hi => by simpa [network] using hq _ ((kept_mem l D i).1 hi)) (v a) (v b)
  · simpa using sufficient pos h (P ∘ v)
      (fun i hi => by simpa [network] using hp (l i) (by simpa [kept_mem] using hi))
      (v.symm a) (v.symm b)

private theorem full_connected (pos : ∀ e, 0 < x e)
    (v : RawVertex x ≃ Fin n) (l : NewEdge x ≃ Fin m) :
    ConnectedWith (network v l) univ := by
  simpa [kept] using (connected_iff pos v l ∅).2 ⟨by simp, by simpa [hit] using base_empty⟩

/-- Turn one choice of a position on each chain in S into a deletion set. -/
private def cuts (S : Finset PetersenEdge) (f : ∀ e ∈ S, Fin (x e)) : Finset (NewEdge x) :=
  S.attach.image (fun e => ⟨e.val, f e.val e.property⟩)

private theorem mem_cuts {S : Finset PetersenEdge} {f : ∀ e ∈ S, Fin (x e)}
    {e : PetersenEdge} {j : Fin (x e)} :
    (⟨e, j⟩ : NewEdge x) ∈ cuts S f ↔ ∃ he : e ∈ S, f e he = j := by
  simp only [cuts, mem_image, mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨i, hi, ⟨⟩⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨he, rfl⟩
    exact ⟨e, he, rfl⟩

private theorem hit_cuts (S : Finset PetersenEdge) (f : ∀ e ∈ S, Fin (x e)) :
    hit (cuts S f) = S := by
  ext e
  rw [mem_hit]
  constructor
  · rintro ⟨j, hj⟩
    exact (mem_cuts.mp hj).choose
  · intro he
    exact ⟨f e he, mem_cuts.mpr ⟨he, rfl⟩⟩

private theorem valid_cuts {S : Finset PetersenEdge} (hs : Base S)
    (f : ∀ e ∈ S, Fin (x e)) : Valid (cuts S f) := by
  refine ⟨?_, by rw [hit_cuts]; exact hs⟩
  rintro ⟨e, i⟩ hi ⟨g, j⟩ hj eq
  change e = g at eq
  subst g
  obtain ⟨he, rfl⟩ := mem_cuts.mp hi
  obtain ⟨_, rfl⟩ := mem_cuts.mp hj
  rfl

private theorem fiber_card (x : PetersenEdge → ℕ) {S : Finset PetersenEdge} (hs : Base S) :
    (((univ : Finset (Finset (NewEdge x))).filter Valid).filter
      (fun D => hit D = S)).card = ∏ e ∈ S, x e := by
  let choices := S.pi (fun e => (univ : Finset (Fin (x e))))
  have size : choices.card = ∏ e ∈ S, x e := by
    simp only [choices, card_pi, card_univ, Fintype.card_fin]
  rw [← size]
  symm
  refine card_bij (fun f _ => cuts S f) ?_ ?_ ?_
  · intro f _
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, valid_cuts hs f⟩, hit_cuts S f⟩
  · intro f _ g _ eq
    funext e he
    have mem : (⟨e, f e he⟩ : NewEdge x) ∈ cuts S g := by
      rw [← eq]
      exact mem_cuts.mpr ⟨he, rfl⟩
    obtain ⟨_, h⟩ := mem_cuts.mp mem
    exact h.symm
  · intro D hd
    obtain ⟨hv, eq⟩ := mem_filter.mp hd
    have inj := (mem_filter.mp hv).2.1
    have exists_cut (e : PetersenEdge) (he : e ∈ S) :
        ∃ i : Fin (x e), (⟨e, i⟩ : NewEdge x) ∈ D :=
      mem_hit.mp (eq.symm ▸ he)
    choose f hf using exists_cut
    refine ⟨f, mem_pi.mpr (fun _ _ => mem_univ _), ?_⟩
    ext ⟨e, i⟩
    rw [mem_cuts]
    constructor
    · rintro ⟨he, rfl⟩
      exact hf e he
    · intro hi
      have he : e ∈ S := eq ▸ mem_hit.mpr ⟨i, hi⟩
      have same : (⟨e, f e he⟩ : NewEdge x) = ⟨e, i⟩ := inj (hf e he) hi rfl
      exact ⟨he, eq_of_heq (Sigma.mk.inj same).2⟩

/-- Complement the operating set and use the fact that no chain was hit twice. -/
private theorem sum_deletions (pos : ∀ e, 0 < x e)
    (v : RawVertex x ≃ Fin n) (l : NewEdge x ≃ Fin m) (p : ℝ) :
    reliability (network v l) p =
      ∑ D ∈ (univ : Finset (Finset (NewEdge x))).filter Valid,
        p ^ (m - (hit D).card) * (1 - p) ^ (hit D).card := by
  rw [reliability, ← sum_filter, powerset_univ]
  symm
  refine sum_bijective (kept l) (kept l).bijective ?_ ?_
  · intro D
    simp only [mem_filter, mem_univ, connected_iff pos]
  · intro D hd
    have hv : Valid D := (mem_filter.mp hd).2
    have same : (hit D).card = D.card := card_image_of_injOn hv.1
    have size : (kept l D).card = m - D.card := by simp [kept, card_compl]
    have le : D.card ≤ m := by simpa [Fintype.card_congr l] using card_le_univ D
    rw [size, same, Nat.sub_sub_self le]

private theorem sum_by_hit (x : PetersenEdge → ℕ) (w : ℕ → ℝ) :
    (∑ D ∈ (univ : Finset (Finset (NewEdge x))).filter Valid, w (hit D).card) =
      ∑ S ∈ (univ : Finset (Finset PetersenEdge)).filter Base,
        ((∏ e ∈ S, x e : ℕ) : ℝ) * w S.card := by
  have maps : ∀ D ∈ (univ : Finset (Finset (NewEdge x))).filter Valid,
      hit D ∈ (univ : Finset (Finset PetersenEdge)).filter Base := by
    intro D hd
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2.2⟩
  rw [← sum_fiberwise_of_maps_to (g := hit) maps]
  refine sum_congr rfl ?_
  intro S hs
  have good : Base S := (mem_filter.mp hs).2
  rw [← fiber_card x good, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro D hd
  rw [(mem_filter.mp hd).2]

private theorem sum_by_size (x : PetersenEdge → ℕ) (w : ℕ → ℝ) :
    (∑ S ∈ (univ : Finset (Finset PetersenEdge)).filter Base,
      ((∏ e ∈ S, x e : ℕ) : ℝ) * w S.card) =
    ∑ k ∈ range 7, ((∑ S ∈ ((univ : Finset PetersenEdge).powersetCard k).filter Base,
      ∏ e ∈ S, x e : ℕ) : ℝ) * w k := by
  have maps : ∀ S ∈ (univ : Finset (Finset PetersenEdge)).filter Base,
      S.card ∈ range 7 := by
    intro S hs
    exact mem_range.mpr (base_bound (mem_filter.mp hs).2)
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) maps]
  refine sum_congr rfl ?_
  intro k _
  rw [Nat.cast_sum, sum_mul]
  refine sum_congr ?_ ?_
  · ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact and_comm
  · intro S hs
    rw [(mem_powersetCard.mp (mem_filter.mp hs).1).2]

private theorem raw_count (pos : ∀ e, 0 < x e) (total : (∑ e, x e) = n + 5) :
    Fintype.card (RawVertex x) = n := by
  have split : ∑ e, (x e - 1 + 1) = n + 5 :=
    total ▸ sum_congr rfl fun e _ => Nat.sub_add_cancel (pos e)
  simp [sum_add_distrib, ZMod.card] at split ⊢
  omega

private theorem law (pos : ∀ e, 0 < x e)
    (v : RawVertex x ≃ Fin n) (l : NewEdge x ≃ Fin m) (p : ℝ) :
    reliability (network v l) p = ∑ k ∈ range 7,
      ((∑ S ∈ ((univ : Finset PetersenEdge).powersetCard k).filter Base,
        ∏ e ∈ S, x e : ℕ) : ℝ) * p ^ (m - k) * (1 - p) ^ k := by
  let w := fun k : ℕ => p ^ (m - k) * (1 - p) ^ k
  rw [sum_deletions pos v l p, sum_by_hit x w, sum_by_size x w]
  exact sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

end ChainReliability

open ChainReliability

theorem OMA.solution : OMA.R_arxiv_2407_20217_R1.H3 := by
  intro n x pos total
  have edges : Fintype.card (NewEdge x) = n + 5 := by simpa using total
  let v := Fintype.equivFinOfCardEq (raw_count pos total)
  let l := Fintype.equivFinOfCardEq edges
  refine ⟨network v l, full_connected pos v l, fun p => ?_⟩
  convert law pos v l p
  rfl

end
