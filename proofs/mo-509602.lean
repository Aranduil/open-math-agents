import OMAStatements.S_mo_509602

open OMA.S_mo_509602 Function

namespace OMA.P_mo_509602

theorem bij_right {A B X Y : Type} (l : A → B) (r : X → Y)
    (hr : Bijective r) : Lifts l r := by
  intro u v h
  let d : B → X := surjInv hr.2 ∘ v
  have hd (b : B) : r (d b) = v b := rightInverse_surjInv hr.2 (v b)
  refine ⟨d, ⟨funext fun a => hr.1 ((hd (l a)).trans (congrFun h a).symm), funext hd⟩, ?_⟩
  intro e he
  exact funext fun b => hr.1 ((congrFun he.2 b).trans (hd b).symm)

theorem surj_left {A B X Y : Type} (l : A → B) (r : X → Y)
    (hl : Surjective l) (haux : Injective l ∨ Injective r) : Lifts l r := by
  intro u v h
  let d : B → X := u ∘ surjInv hl
  have hd (b : B) : r (d b) = v b := by
    change r (u (surjInv hl b)) = v b
    rw [show r (u (surjInv hl b)) = v (l (surjInv hl b)) from congrFun h _,
      rightInverse_surjInv hl b]
  have hc : d ∘ l = u := by
    funext a
    rcases haux with hi | hi
    · exact congrArg u (hi (rightInverse_surjInv hl (l a)))
    · exact hi ((hd (l a)).trans (congrFun h a).symm)
  refine ⟨d, ⟨hc, funext hd⟩, ?_⟩
  intro e he
  funext b
  obtain ⟨a, rfl⟩ := hl b
  exact (congrFun he.1 a).trans (congrFun hc a).symm

theorem reflect_left {A B X Y : Type} (l : A → B) (r : X → Y)
    (hl : Nonempty B → Nonempty A) (hr : Bijective r ∨ IsEmpty X) : Lifts l r := by
  rcases hr with hr | hr
  · exact bij_right l r hr
  · intro u v h
    have hb (b : B) : False := by
      obtain ⟨a⟩ := hl ⟨b⟩
      exact hr.false (u a)
    exact ⟨fun b => (hb b).elim, ⟨funext fun a => (hb (l a)).elim,
      funext fun b => (hb b).elim⟩, fun e _ => funext fun b => (hb b).elim⟩

theorem enlarge {L R L' R' : MapClass} (h : IsOFS L R)
    (hl : ∀ {A B : Type} (f : A → B), L f → L' f)
    (hr : ∀ {A B : Type} (f : A → B), R f → R' f)
    (ho : ∀ {A B X Y : Type} (l : A → B) (r : X → Y), L' l → R' r → Lifts l r)
    {A B : Type} (f : A → B) : (L f ↔ L' f) ∧ (R f ↔ R' f) := by
  obtain ⟨iso, lc, rc, fac, lift⟩ := h
  obtain ⟨X, l, r, ll, rr, e⟩ := fac f
  constructor
  · refine ⟨hl f, ?_⟩
    intro lf
    obtain ⟨d, ⟨hd, hd'⟩, _⟩ := ho f r lf (hr r rr) l id (by simpa using e)
    obtain ⟨z, hz, hu⟩ := lift l r ll rr l r rfl
    have h1 : d ∘ r = z := hu _ ⟨by rw [comp_assoc, e, hd], by rw [← comp_assoc, hd']; rfl⟩
    have h2 : id = z := hu _ ⟨rfl, rfl⟩
    have hbij : Bijective r := ⟨fun x y hxy => by
      have h3 := congrFun (h1.trans h2.symm) x
      have h4 := congrFun (h1.trans h2.symm) y
      exact h3.symm.trans ((congrArg d hxy).trans h4),
      fun b => ⟨d b, congrFun hd' b⟩⟩
    rw [← e]
    exact lc l r ll (iso r hbij).1
  · refine ⟨hr f, ?_⟩
    intro rf
    obtain ⟨d, ⟨hd, hd'⟩, _⟩ := ho l f (hl l ll) rf id r (by simpa using e.symm)
    obtain ⟨z, hz, hu⟩ := lift l r ll rr l r rfl
    have h1 : l ∘ d = z := hu _ ⟨by rw [comp_assoc, hd]; rfl, by rw [← comp_assoc, e, hd']⟩
    have h2 : id = z := hu _ ⟨rfl, rfl⟩
    have hbij : Bijective l := ⟨fun x y hxy => by
      have h3 := congrFun hd x
      have h4 := congrFun hd y
      exact h3.symm.trans ((congrArg d hxy).trans h4),
      fun b => ⟨d b, congrFun (h1.trans h2.symm) b⟩⟩
    rw [← e]
    exact rc l r (iso l hbij).2 rr

theorem noninj {A B X Y : Type} {l : A → B} {r : X → Y}
    (h : Lifts l r) (hl : ¬ Injective l) : Injective r := by
  classical
  unfold Injective at hl
  push_neg at hl
  obtain ⟨a, b, he, hn⟩ := hl
  intro x y hxy
  let u : A → X := fun t => if t = b then y else x
  obtain ⟨d, ⟨hd, _⟩, _⟩ := h u (fun _ => r x) (funext fun t => by
    simp [u, apply_ite, hxy])
  have h1 := congrFun hd a
  have h2 := congrFun hd b
  change d (l a) = u a at h1
  change d (l b) = u b at h2
  have h3 : u a = u b := h1.symm.trans ((congrArg d he).trans h2)
  simpa [u, hn] using h3

theorem nonsurj {A B X Y : Type} {l : A → B} {r : X → Y}
    (h : Lifts l r) (hl : ¬ Surjective l) (hx : Nonempty X) : Bijective r := by
  classical
  unfold Surjective at hl
  push_neg at hl
  obtain ⟨b, hb⟩ := hl
  constructor
  · intro x y hxy
    let d : B → X := fun t => if t = b then y else x
    obtain ⟨z, _, hu⟩ := h (fun _ => x) (fun _ => r x) rfl
    have h1 : d = z := hu d ⟨funext fun a => by simp [d, hb a], funext fun t => by
      simp [d, apply_ite, hxy]⟩
    have h2 : (fun _ => x) = z := hu _ ⟨rfl, rfl⟩
    simpa [d] using congrFun (h2.trans h1.symm) b
  · obtain ⟨x⟩ := hx
    intro y
    let v : B → Y := fun t => if t = b then y else r x
    obtain ⟨d, ⟨_, hd⟩, _⟩ := h (fun _ => x) v (funext fun a => by simp [v, hb a])
    exact ⟨d b, by simpa [v] using congrFun hd b⟩

theorem empty_left {A B X Y : Type} {l : A → B} {r : X → Y}
    (h : Lifts l r) (ha : ¬ Nonempty A) (hb : Nonempty B) : Bijective r := by
  have hl : ¬ Surjective l := fun hs => by
    obtain ⟨b⟩ := hb
    obtain ⟨a, _⟩ := hs b
    exact ha ⟨a⟩
  by_cases hx : Nonempty X
  · exact nonsurj h hl hx
  · refine ⟨fun x => (hx ⟨x⟩).elim, ?_⟩
    intro y
    let u : A → X := fun a => (ha ⟨a⟩).elim
    obtain ⟨d, ⟨_, hd⟩, _⟩ := h u (fun _ => y) (funext fun a => (ha ⟨a⟩).elim)
    obtain ⟨b⟩ := hb
    exact ⟨d b, congrFun hd b⟩

end OMA.P_mo_509602

open OMA.P_mo_509602

theorem OMA.solution : type_of% @OMA.S_mo_509602.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R h
    by_cases hE : ∃ (A B : Type) (f : A → B), L f ∧ ¬ (Nonempty B → Nonempty A)
    · obtain ⟨A, B, f, hf, he⟩ := hE
      push_neg at he
      left
      intro C D g
      have hh := enlarge (L' := fun {_ _} _ => True) (R' := fun {_ _} r => Bijective r)
        h (fun _ _ => trivial) (fun r hr => empty_left (h.2.2.2.2 f r hf hr) (fun ⟨a⟩ => he.2.false a) he.1)
        (fun l r _ hr => bij_right l r hr) g
      exact ⟨hh.1.mpr trivial, hh.2⟩
    have hL {A B : Type} (f : A → B) (hf : L f) : Nonempty B → Nonempty A := by
      by_contra hn
      exact hE ⟨A, B, f, hf, hn⟩
    by_cases hS : ∃ (A B : Type) (f : A → B), L f ∧ ¬ Surjective f
    · obtain ⟨A, B, f, hf, hn⟩ := hS
      right; right; right
      intro C D g
      exact enlarge h hL (fun {X Y} r hr => by
        by_cases hx : Nonempty X
        · exact Or.inl (nonsurj (h.2.2.2.2 f r hf hr) hn hx)
        · exact Or.inr ⟨fun x => hx ⟨x⟩⟩) (fun l r hl hr => reflect_left l r hl hr) g
    have hs {A B : Type} (f : A → B) (hf : L f) : Surjective f := by
      by_contra hn
      exact hS ⟨A, B, f, hf, hn⟩
    by_cases hI : ∃ (A B : Type) (f : A → B), L f ∧ ¬ Injective f
    · obtain ⟨A, B, f, hf, hn⟩ := hI
      right; right; left
      intro C D g
      exact enlarge h hs (fun r hr => noninj (h.2.2.2.2 f r hf hr) hn)
        (fun l r hl hr => surj_left l r hl (Or.inr hr)) g
    right; left
    intro C D g
    have hh := enlarge (L' := fun {_ _} l => Bijective l) (R' := fun {_ _} _ => True)
      h (fun f hf => ⟨by by_contra hn; exact hI ⟨_, _, f, hf, hn⟩, hs f hf⟩)
      (fun _ _ => trivial) (fun l r hl _ => surj_left l r hl.2 (Or.inl hl.1)) g
    exact ⟨hh.1, hh.2.mpr trivial⟩
  · refine ⟨fun f h => ⟨trivial, h⟩, fun _ _ _ _ => trivial,
      fun _ _ hf hg => hg.comp hf, ?_, fun l r _ hr => bij_right l r hr⟩
    intro A B f
    exact ⟨B, f, id, trivial, bijective_id, rfl⟩
  · refine ⟨fun f h => ⟨h, trivial⟩, fun _ _ hf hg => hg.comp hf,
      fun _ _ _ _ => trivial, ?_, fun l r hl _ => surj_left l r hl.2 (Or.inl hl.1)⟩
    intro A B f
    exact ⟨A, id, f, bijective_id, trivial, rfl⟩
  · refine ⟨fun f h => ⟨h.2, h.1⟩, fun _ _ hf hg => hg.comp hf,
      fun _ _ hf hg => hg.comp hf, ?_, fun l r hl hr => surj_left l r hl (Or.inr hr)⟩
    intro A B f
    exact ⟨Set.range f, fun a => ⟨f a, ⟨a, rfl⟩⟩, Subtype.val,
      fun ⟨b, a, ha⟩ => ⟨a, Subtype.ext ha⟩, Subtype.val_injective, rfl⟩
  · refine ⟨fun f h => ⟨fun ⟨b⟩ => ⟨Classical.choose (h.2 b)⟩, Or.inl h⟩,
      fun _ _ hf hg hc => hf (hg hc), ?_, ?_, fun l r hl hr => reflect_left l r hl hr⟩
    · intro A B C f g hf hg
      rcases hf with hf | hf
      · rcases hg with hg | hg
        · exact Or.inl (hg.comp hf)
        · exact Or.inr ⟨fun a => hg.false (f a)⟩
      · exact Or.inr hf
    · intro A B f
      by_cases ha : Nonempty A
      · exact ⟨B, f, id, fun _ => ha, Or.inl bijective_id, rfl⟩
      · exact ⟨A, id, f, id, Or.inr ⟨fun a => ha ⟨a⟩⟩, rfl⟩
