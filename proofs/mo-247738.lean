import OMAStatements.S_mo_247738

open OMA.S_mo_247738

/-- Adjacency of the circulant graph `C₁₅(1, 4, 5, 6)`, on naturals. -/
private abbrev adjB (a b : ℕ) : Bool :=
  let r := (b+15-a)%5
  a != b && (r == 0 || r == 1 || r == 4)

private theorem adjB_symm : ∀ a b : Fin 15, adjB a.val b.val = true → adjB b.val a.val = true := by
  decide +kernel

private theorem adjB_irrefl : ∀ a : Fin 15, ¬ adjB a.val a.val = true := by
  decide +kernel

/-- The circulant graph `C₁₅(1, 4, 5, 6)`: independence number 2, chromatic number 8. -/
private def G15 : SimpleGraph (Fin 15) where
  Adj a b := adjB a.val b.val = true
  symm := ⟨fun a b h => adjB_symm a b h⟩
  loopless := ⟨fun a h => adjB_irrefl a h⟩

private theorem adj_shift : ∀ a x y : Fin 15,
    adjB (x - a).val (y - a).val = adjB x.val y.val := by
  decide +kernel

private theorem no_indep_triple : ∀ a b c : Fin 15, a ≠ b → a ≠ c → b ≠ c →
    adjB a.val b.val = true ∨ adjB a.val c.val = true ∨ adjB b.val c.val = true := by
  decide +kernel

private theorem diam_two : ∀ u v : Fin 15, u = v ∨ adjB u.val v.val = true ∨
    ∃ w : Fin 15, adjB u.val w.val = true ∧ adjB w.val v.val = true := by
  decide +kernel

private theorem not_col7 : ¬ G15.Colorable 7 := by
  rintro ⟨C⟩
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := C) (n := 2)
    (by simp)
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  rcases no_indep_triple a b c hab hac hbc with h | h | h
  · exact C.valid (v := a) (w := b) h (ha.trans hb.symm)
  · exact C.valid (v := a) (w := c) h (ha.trans hc.symm)
  · exact C.valid (v := b) (w := c) h (hb.trans hc.symm)

private abbrev stepB (a b c d x y : Fin 15) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = c)

private abbrev relP (a b c d x y : Fin 15) : Prop :=
  stepB a b c d x y ∨ ∃ z : Fin 15, stepB a b c d x z ∧ stepB a b c d z y

private abbrev Good (f : Fin 15 → Fin 7) (a b c d : Fin 15) : Prop :=
  f a = f b ∧ f c = f d ∧
    ∀ x y : Fin 15, adjB x.val y.val = true → f x = f y → relP a b c d x y

private abbrev decF (code x : ℕ) : Fin 7 :=
  ⟨(code / 7 ^ x) % 7, Nat.mod_lt _ (by norm_num)⟩

private theorem contract_colorable (S : Set (Sym2 (Fin 15))) (f : Fin 15 → Fin 7)
    (h1 : ∀ x y, s(x, y) ∈ S → f x = f y)
    (h2 : ∀ x y, G15.Adj x y → f x = f y →
      Quot.mk (fun a b : Fin 15 => s(a, b) ∈ S) x = Quot.mk (fun a b : Fin 15 => s(a, b) ∈ S) y) :
    (contract G15 S).Colorable 7 := by
  refine ⟨SimpleGraph.Coloring.mk (Quot.lift f (fun a b h => h1 a b h)) ?_⟩
  intro x y hxy
  rw [contract, SimpleGraph.fromRel_adj] at hxy
  obtain ⟨hne, h | h⟩ := hxy
  · obtain ⟨a, b, rfl, rfl, hab⟩ := h
    intro heq
    exact hne (h2 a b hab heq)
  · obtain ⟨a, b, rfl, rfl, hab⟩ := h
    intro heq
    exact hne (h2 a b hab heq.symm).symm

private theorem good_colorable {a b c d : Fin 15} {f : Fin 15 → Fin 7} (S : Set (Sym2 (Fin 15)))
    (hS : ∀ e, e ∈ S ↔ e = s(a, b) ∨ e = s(c, d)) (hg : Good f a b c d) :
    (contract G15 S).Colorable 7 := by
  obtain ⟨h1, h2, h3⟩ := hg
  have hstep : ∀ x y, stepB a b c d x y → s(x, y) ∈ S := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (hS _).2 (Or.inl rfl)
    · exact (hS _).2 (Or.inl Sym2.eq_swap)
    · exact (hS _).2 (Or.inr rfl)
    · exact (hS _).2 (Or.inr Sym2.eq_swap)
  apply contract_colorable S f
  · intro x y hxy
    rcases (hS _).1 hxy with h | h
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h1.symm
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2
      · exact h2.symm
  · intro x y hadj hf
    rcases h3 x y hadj hf with h | ⟨z, hz1, hz2⟩
    · exact Quot.sound (hstep _ _ h)
    · exact (Quot.sound (hstep _ _ hz1)).trans (Quot.sound (hstep _ _ hz2))

private theorem step_shift {a b c d x y : Fin 15}
    (h : stepB 0 (b - a) (c - a) (d - a) (x - a) (y - a)) : stepB a b c d x y := by
  simpa [stepB, sub_eq_zero, sub_left_inj] using h

private theorem good_shift {a b c d : Fin 15} {f : Fin 15 → Fin 7}
    (hg : Good f 0 (b - a) (c - a) (d - a)) : Good (fun x => f (x - a)) a b c d := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨by simpa using h1, h2, ?_⟩
  intro x y hadj hf
  have hadj' : adjB (x - a).val (y - a).val = true := by rw [adj_shift]; exact hadj
  rcases h3 (x - a) (y - a) hadj' hf with h | ⟨z, hz1, hz2⟩
  · exact Or.inl (step_shift h)
  · refine Or.inr ⟨z + a, step_shift ?_, step_shift ?_⟩
    · rw [add_sub_cancel_right]; exact hz1
    · rw [add_sub_cancel_right]; exact hz2


-- Each residue mod 5 gives a clique of three interchangeable vertices.
-- Rotate to start at zero. Reflect if needed so b lies in clique 0 or 1.
-- Colors 0 and (for disjoint edges) 1 go to the contracted vertices.
-- Each base-7 template colors the remaining vertices in each clique in order.
private def templates : Array ℕ := #[
  0,1384258498595,706006954679,0,678323086055,682276092455,0,
  0,1360524812879,1358546544851,17897601071,0,0,2077339949,
  17810420381,696120673920,692164373256,0,0,98966350356,696120673926,
  1370433567293,1384258027907,706007005079,0,678322783529,678321371741,0,
  0,1356569234915,1384252448669,13941300407,0,0,27765931871,
  13855584707,692164373256,692164070730,872146354008,0,124673060322,692164442640]

private def paint (b c d x : Fin 15) : Fin 7 :=
  let cl (z : ℕ) := if b.val%5=4 then (15-z)%5 else z%5
  let key (z : Fin 15) := if z=0 ∨ z=b then 5 else cl z
  let u := min (key c) (key d)
  let v := max (key c) (key d)
  let free (z : ℕ) := if z=0 ∨ z=b.val ∨ z=c.val ∨ z=d.val then 0 else 1
  let rank := free (x.val-5)+free (x.val-10)
  if x=0 ∨ x=b then 0 else if x=c ∨ x=d then (if v=5 then 0 else 1)
  else decF templates[(if b.val%5=0 then 0 else 21)+v*(v+1)/2+u]!
    (cl x + 5*rank)

set_option maxHeartbeats 40000000 in
private theorem test (b : Fin 15) : ∀ c d : Fin 15, adjB 0 b.val = true →
    adjB c.val d.val = true → Good (paint b c d) 0 b c d := by
  fin_cases b <;> decide +kernel

private theorem pair_good (a b c d : Fin 15) (hab : adjB a.val b.val = true)
    (hcd : adjB c.val d.val = true) : ∃ f : Fin 15 → Fin 7, Good f a b c d := by
  have h0 : adjB (0 : Fin 15).val (b - a).val = true := by
    have := adj_shift a a b
    rw [sub_self] at this
    rw [this]; exact hab
  have h1 : adjB (c - a).val (d - a).val = true := by rw [adj_shift]; exact hcd
  exact ⟨_, good_shift (test (b-a) (c-a) (d-a) h0 h1)⟩

theorem OMA.solution : type_of% @OMA.S_mo_247738.main := by
  have hG : (7 : ℕ∞) < G15.chromaticNumber := by
    by_contra h
    exact not_col7 (SimpleGraph.chromaticNumber_le_iff_colorable.1 (not_lt.1 h))
  refine ⟨15, G15, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun u v => ?_⟩
    rcases diam_two u v with rfl | h | ⟨w, h1, h2⟩
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (G := G15) h
    · exact (SimpleGraph.Adj.reachable (G := G15) h1).trans (SimpleGraph.Adj.reachable (G := G15) h2)
  · intro h
    have h02 : G15.Adj 0 2 := by rw [h]; simp
    exact absurd h02 (show ¬ adjB 0 2 = true by decide)
  · have h01 : s((0 : Fin 15), (1 : Fin 15)) ∈ G15.edgeSet := by
      rw [SimpleGraph.mem_edgeSet]; show adjB 0 1 = true; decide
    have h04 : s((0 : Fin 15), (4 : Fin 15)) ∈ G15.edgeSet := by
      rw [SimpleGraph.mem_edgeSet]; show adjB 0 4 = true; decide
    exact (Set.one_lt_ncard_iff (Set.toFinite _)).2 ⟨_, _, h01, h04, by decide⟩
  · intro S hS h1 h2
    refine lt_of_le_of_lt (SimpleGraph.Colorable.chromaticNumber_le ?_) hG
    obtain ⟨e,f,rfl⟩ : ∃ e f, S = {e,f} := by
      rcases (show S.card=1 ∨ S.card=2 by omega) with h|h
      · obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp h
        exact ⟨e,e,by simp⟩
      obtain ⟨e,f,_,rfl⟩ := Finset.card_eq_two.mp h
      exact ⟨e,f,rfl⟩
    induction e using Sym2.ind with
    | _ a b =>
      induction f using Sym2.ind with
      | _ c d =>
        obtain ⟨g,h⟩ := pair_good a b c d
          (by change G15.Adj a b; rw [← SimpleGraph.mem_edgeSet]; exact hS (by simp))
          (by change G15.Adj c d; rw [← SimpleGraph.mem_edgeSet]; exact hS (by simp))
        exact good_colorable _ (by simp) h
